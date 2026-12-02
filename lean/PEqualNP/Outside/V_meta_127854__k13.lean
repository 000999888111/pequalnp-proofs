import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127854__k13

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

namespace Transfer
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem simplify_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (b : Bool)
    (hand : op = GateOp.and → b = false) (hor : op = GateOp.or → b = true)
    (hc : Sum.inl b ∈ ins) : ∃ c, (simplify op m ins).2 = Sum.inl c := by
  rcases hop with rfl | rfl | rfl
  · have := hand rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpAnd]
  · have := hor rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨d, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem elimStep_none (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (c : Bool) (hc : acc.1.getD k (Sum.inl false) = Sum.inl c) :
    (elimStep n acc g).2.length = acc.2.length := by
  have hnone : (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
    apply simplify_count
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h; simpa using hg.2 h
    · exact ⟨c, List.mem_map.2 ⟨k, hk, hc⟩⟩
  show (acc.2 ++ (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
  rw [hnone]; simp

def fixBit (g : Gate) : Bool :=
  match g.op with
  | GateOp.or => true
  | _ => false

theorem elimStep_const (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (hc : acc.1.getD k (Sum.inl false) = Sum.inl (fixBit g)) :
    ∃ c, (elimStep n acc g).1.getD acc.1.length (Sum.inl false) = Sum.inl c := by
  have e : (elimStep n acc g).1.getD acc.1.length (Sum.inl false)
      = (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2 := getD_snoc_eq _ _ _
  rw [e]
  apply simplify_const _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
    (fixBit g)
  · intro h; simp [fixBit, h]
  · intro h; simp [fixBit, h]
  · exact List.mem_map.2 ⟨k, hk, hc⟩

theorem suppsFrom_append {n : ℕ} (pre post : List Gate) (L : List (Finset (Fin n))) :
    suppsFrom (pre ++ post) L = suppsFrom post (suppsFrom pre L) := by
  simp [suppsFrom, List.foldl_append]

theorem length_suppsFrom {n : ℕ} (gs : List Gate) : ∀ L : List (Finset (Fin n)),
    (suppsFrom gs L).length = L.length + gs.length := by
  induction gs with
  | nil => intro L; rfl
  | cons g gs ih =>
    intro L
    have h : suppsFrom (g :: gs) L = suppsFrom gs (L ++ [gateSupp L g]) := rfl
    rw [h, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem supp_noreadD (n : ℕ) (D : ℕ → Prop) (gs : List Gate) :
    ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, ∀ a ∈ g.inputs, ¬ D a) → (∀ j : ℕ, ¬ D j → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, ¬ D j → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (hno g List.mem_cons_self a ha) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem two_saved (n : ℕ) (gs : List Gate) (hnok : ∀ g ∈ gs, NOk g) (o : ℕ)
    (hdep : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅)
    (hout : ∀ b c, (elim n gs (initStats n b, [])).1.getD o (Sum.inl false) ≠ Sum.inl c) :
    ∃ b, (elim n gs (initStats n b, [])).2.length + 2 ≤ gs.length := by
  have hon : o ≠ n := by
    intro e
    apply hout false false
    rw [e, elim_getD n n _ gs _ (by simp [initStats])]
    exact initStats_last n false
  by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
  swap
  · exfalso
    push Not at hread
    exact supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) o hon hdep
  obtain ⟨g, hg, hng⟩ := hread
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hg
  have hgn : NOk g := hnok g hg
  have hpren : ∀ g' ∈ pre, NOk g' := fun g' h => hnok g' (List.mem_append_left _ h)
  have hpostn : ∀ g' ∈ post, NOk g' :=
    fun g' h => hnok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hsplit : ∀ b, elim n (pre ++ g :: post) (initStats n b, [])
      = elim n post (elimStep n (elim n pre (initStats n b, [])) g) :=
    fun b => by rw [elim_append, elim_cons]
  have hAn : ∀ b, (elim n pre (initStats n b, [])).1.getD n (Sum.inl false) = Sum.inl b := by
    intro b
    rw [elim_getD n n _ pre _ (by simp [initStats])]
    exact initStats_last n b
  have hAl : ∀ b, (elim n pre (initStats n b, [])).1.length = n + 1 + pre.length := by
    intro b
    rw [elim_fst_len]
    simp [initStats]
  have hA2 : ∀ b, (elim n pre (initStats n b, [])).2.length ≤ 0 + pre.length :=
    fun b => elim_len n pre (initStats n b, [])
  have hB2 := fun b => elimStep_none n (elim n pre (initStats n b, [])) g hgn n hng b (hAn b)
  have hBl : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.length
      = n + 1 + pre.length + 1 := by
    intro b
    simp [elimStep, hAl b]
  have hBn : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.getD n (Sum.inl false)
      = Sum.inl b := by
    intro b
    show ((elim n pre (initStats n b, [])).1 ++ [_]).getD n _ = _
    rw [getD_snoc_ne _ _ _ _ (by rw [hAl b]; omega)]
    exact hAn b
  have hF := fun b => elim_len n post (elimStep n (elim n pre (initStats n b, [])) g)
  have hlen : (pre ++ g :: post).length = pre.length + post.length + 1 := by
    simp only [List.length_append, List.length_cons]; omega
  by_cases h1 : ∃ g' ∈ pre, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 : (elim n pre (initStats n false, [])).2.length + 1 ≤ 0 + pre.length :=
      elim_len_lt n n pre (initStats n false, []) hpren (by simp [initStats])
        ⟨false, initStats_last n false⟩ h1
    have := hF false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  by_cases h2 : ∃ g' ∈ post, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 := elim_len_lt n n post (elimStep n (elim n pre (initStats n false, [])) g) hpostn
      (by rw [hBl]; omega) ⟨false, hBn false⟩ h2
    have := hA2 false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  obtain ⟨c, hc⟩ := elimStep_const n (elim n pre (initStats n (fixBit g), [])) g hgn n hng
    (hAn (fixBit g))
  rw [hAl (fixBit g)] at hc
  refine ⟨fixBit g, ?_⟩
  by_cases h3 : ∃ g' ∈ post, (n + 1 + pre.length) ∈ g'.inputs
  · have a1 := elim_len_lt n (n + 1 + pre.length) post
      (elimStep n (elim n pre (initStats n (fixBit g), [])) g) hpostn
      (by rw [hBl]; omega) ⟨c, hc⟩ h3
    have := hA2 (fixBit g)
    have := hB2 (fixBit g)
    rw [hsplit, hlen]
    omega
  · exfalso
    have hom : o ≠ n + 1 + pre.length := by
      intro e
      apply hout (fixBit g) c
      rw [hsplit, e, elim_getD n _ _ post _ (by rw [hBl]; omega)]
      exact hc
    push Not at h1 h2 h3
    have hs : suppsFrom (pre ++ g :: post) (inputSupps (n + 1))
        = suppsFrom post (suppsFrom pre (inputSupps (n + 1))
          ++ [gateSupp (suppsFrom pre (inputSupps (n + 1))) g]) := by
      rw [suppsFrom_append]; rfl
    rw [hs] at hdep
    have hL := supp_noread n pre (inputSupps (n + 1)) h1 (inputSupps_noread n)
    have hLl : (suppsFrom pre (inputSupps (n + 1))).length = n + 1 + pre.length := by
      rw [length_suppsFrom]
      simp [inputSupps]
    refine supp_noreadD n (fun j => j = n ∨ j = n + 1 + pre.length) post _ ?_ ?_ o
      (by simp [hon, hom]) hdep
    · intro g' hg' a ha hD
      rcases hD with rfl | rfl
      · exact h2 g' hg' ha
      · exact h3 g' hg' ha
    · intro j hj
      have hj' : j ≠ n ∧ j ≠ n + 1 + pre.length := by
        constructor
        · exact fun e => hj (Or.inl e)
        · exact fun e => hj (Or.inr e)
      rw [getD_snoc_ne _ _ _ _ (by rw [hLl]; exact hj'.2)]
      exact hL j hj'.1

theorem gate_elim_two (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∀ b : Bool, ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hl : gs.length = C.gates.length := by simp [hgs]
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  have hinv : ∀ (b : Bool) (y : Fin n → Bool),
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool)))
        (elim n gs (initStats n b, [])) := by
    intro b y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ (b : Bool) (y : Fin n → Bool),
      statVal (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y))
        ((elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false)) = f (Fin.snoc y b) := by
    intro b y
    rw [((hinv b y).2 C.output).2, hevg]
  have hout : ∀ b c,
      (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) ≠ Sum.inl c := by
    intro b c hst
    obtain ⟨y, y', hne⟩ := hnc b
    apply hne
    rw [← hval b y, ← hval b y', hst]; rfl
  have hsupp : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD C.output ∅ := by
    by_contra hns
    obtain ⟨x, hx⟩ := hdep
    apply hx
    have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hevg, ← hevg]
    exact hag
  obtain ⟨b, hb⟩ := two_saved n gs hnok C.output hsupp hout
  cases hst : (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) with
  | inl c => exact absurd hst (hout b c)
  | inr j =>
    refine ⟨b, (elim n gs (initStats n b, [])).2.length, by omega,
      ⟨(elim n gs (initStats n b, [])).2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval b y
    rw [hst] at this
    exact this

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

end Transfer


namespace Cof0
abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
def w0:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w1:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w2:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w3:=0xcccccccccccccccccccccccccccccccc
def w4:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w5:=0xf000f000f000f000f000f000f000f00
def w6:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w7:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w8:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w9:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w10:=0xf300f300f300f300f300f300f300f300
def w11:=0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w12:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w13:=0xc000c000c000c000c000c000c000c00
def w14:=0xfafafafafafafafafafafafafafafafa
def w15:=0x55005500550055005500550055005500
def w16:=0xf3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0
def w17:=0xfc00fc00fc00fc00fc00fc00fc00fc00
def w18:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w19:=0x33003300330033003300330033003300
def w20:=0xf500f500f500f500f500f500f500f500
def w21:=0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w22:=0xa000a000a000a000a000a000a000a00
def w23:=0xa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa
def w24:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w25:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w26:=0xf000f000f000f000f000f000f000f0
def w27:=0x3000300030003000300030003000300
def w28:=0xf000f000f000f000f000f000f000f000
def w29:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w30:=0x50505050505050505050505050505050
def w31:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def w32:=0x22aa22aa22aa22aa22aa22aa22aa22aa
def w33:=0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w34:=0xaf00af00af00af00af00af00af00af00
def w35:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w36:=0xf5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0
def w37:=0xfa00fa00fa00fa00fa00fa00fa00fa00
def w38:=0x88888888888888888888888888888888
def w39:=0xafaaafaaafaaafaaafaaafaaafaaafaa
def w40:=0xaa00aa00aa00aa00aa00aa00aa00aa0
def w41:=0xff00ff00ff00ff00ff00ff00ff00ff0
def w42:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w43:=0x5000500050005000500050005000500
def w44:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w45:=0x44444444444444444444444444444444
def w46:=0x8aa08aa08aa08aa08aa08aa08aa08aa
def w47:=0xcae0cae0cae0cae0cae0cae0cae0cae
def w48:=0x30f030f030f030f030f030f030f030f0
def w49:=0xa8a0a8a0a8a0a8a0a8a0a8a0a8a0a8a0
def w50:=0xaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a
def w51:=0xeca0eca0eca0eca0eca0eca0eca0eca0
def w52:=0xf5a0f5a0f5a0f5a0f5a0f5a0f5a0f5a0
def w53:=0xfa50fa50fa50fa50fa50fa50fa50fa50
def w54:=0xff0cff0cff0cff0cff0cff0cff0cff0c
def w55:=0x50f050f050f050f050f050f050f050f0
def w56:=0x5f005f005f005f005f005f005f005f00
def w57:=0xf0faf0faf0faf0faf0faf0faf0faf0fa
def w58:=0xff0aff0aff0aff0aff0aff0aff0aff0a
def w59:=0xcaa0caa0caa0caa0caa0caa0caa0caa
def w60:=0x55505550555055505550555055505550
def w61:=0xaca0aca0aca0aca0aca0aca0aca0aca0
def w62:=0xdc50dc50dc50dc50dc50dc50dc50dc50
def w63:=0xf3a2f3a2f3a2f3a2f3a2f3a2f3a2f3a2
def w64:=0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w65:=0xe0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a
def w66:=0x77007700770077007700770077007700
def w67:=0xacacacacacacacacacacacacacacacac
def w68:=0xae00ae00ae00ae00ae00ae00ae00ae00
def w69:=0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
def w70:=0xccaaccaaccaaccaaccaaccaaccaaccaa
def w71:=0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
def w72:=0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w73:=0x20a020a020a020a020a020a020a020a
def w74:=0xc080c080c080c080c080c080c080c08
def w75:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc
def w76:=0xcf00cf00cf00cf00cf00cf00cf00cf0
def w77:=0x3f003f003f003f003f003f003f003f00
def w78:=0x8c008c008c008c008c008c008c008c00
def w79:=0xa200a200a200a200a200a200a200a200
def w80:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def w81:=0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w82:=0xa000a000a000a000a000a000a000a
def w83:=0x2aa02aa02aa02aa02aa02aa02aa02aa
def w84:=0xfaa0faa0faa0faa0faa0faa0faa0faa
def w85:=0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w86:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w87:=0x51505150515051505150515051505150
def w88:=0xa000a000a000a000a000a000a000a000
def w89:=0xa2a0a2a0a2a0a2a0a2a0a2a0a2a0a2a0
def w90:=0xafa0afa0afa0afa0afa0afa0afa0afa0
def w91:=0xb3a0b3a0b3a0b3a0b3a0b3a0b3a0b3a0
def w92:=0xc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc
def w93:=0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w94:=0xfc54fc54fc54fc54fc54fc54fc54fc54
def w95:=0xfeaafeaafeaafeaafeaafeaafeaafeaa
def w96:=0xae00ae00ae00ae00ae00ae00ae00ae
def w97:=0x3f003f003f003f003f003f003f003f0
def w98:=0x22222222222222222222222222222222
def w99:=0x30303030303030303030303030303030
def w100:=0x4c444c444c444c444c444c444c444c44
def w101:=0x54505450545054505450545054505450
def w102:=0x5d005d005d005d005d005d005d005d00
def w103:=0x73507350735073507350735073507350
def w104:=0xaa22aa22aa22aa22aa22aa22aa22aa22
def w105:=0xacaaacaaacaaacaaacaaacaaacaaacaa
def w106:=0xbb00bb00bb00bb00bb00bb00bb00bb00
def w107:=0xcc44cc44cc44cc44cc44cc44cc44cc44
def w108:=0xe0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0
def w109:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w110:=0xf2faf2faf2faf2faf2faf2faf2faf2fa
def w111:=0xf700f700f700f700f700f700f700f700
def w112:=0xf8f0f8f0f8f0f8f0f8f0f8f0f8f0f8f0
def w113:=0xfbaafbaafbaafbaafbaafbaafbaafbaa
def w114:=0xfca8fca8fca8fca8fca8fca8fca8fca8
def w115:=0x3020302030203020302030203020302
def w116:=0x3300330033003300330033003300330
def w117:=0x3aa03aa03aa03aa03aa03aa03aa03aa
def w118:=0x5500550055005500550055005500550
def w119:=0x7000700070007000700070007000700
def w120:=0x80a080a080a080a080a080a080a080a
def w121:=0xaf00af00af00af00af00af00af00af0
def w122:=0xcc00cc00cc00cc00cc00cc00cc00cc0
def w123:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w124:=0x23002300230023002300230023002300
def w125:=0x32fa32fa32fa32fa32fa32fa32fa32fa
def w126:=0x44f444f444f444f444f444f444f444f4
def w127:=0x51005100510051005100510051005100
def w128:=0x54005400540054005400540054005400
def w129:=0x5af05af05af05af05af05af05af05af0
def w130:=0x5d0c5d0c5d0c5d0c5d0c5d0c5d0c5d0c
def w131:=0x8a0a8a0a8a0a8a0a8a0a8a0a8a0a8a0a
def w132:=0x8c888c888c888c888c888c888c888c88
def w133:=0x8f888f888f888f888f888f888f888f88
def w134:=0xa00aa00aa00aa00aa00aa00aa00aa00a
def w135:=0xa3a0a3a0a3a0a3a0a3a0a3a0a3a0a3a0
def w136:=0xa800a800a800a800a800a800a800a800
def w137:=0xaa08aa08aa08aa08aa08aa08aa08aa08
def w138:=0xae0cae0cae0cae0cae0cae0cae0cae0c
def w139:=0xaf0aaf0aaf0aaf0aaf0aaf0aaf0aaf0a
def w140:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w141:=0xce0ace0ace0ace0ace0ace0ace0ace0a
def w142:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w143:=0xee00ee00ee00ee00ee00ee00ee00ee00
def w144:=0xf50af50af50af50af50af50af50af50a
def w145:=0xfbfafbfafbfafbfafbfafbfafbfafbfa
def w146:=0xfefafefafefafefafefafefafefafefa
def w147:=0x5aa05aa05aa05aa05aa05aa05aa05aa
def w148:=0x5f005f005f005f005f005f005f005f0
def w149:=0x8080808080808080808080808080808
def w150:=0x8880888088808880888088808880888
def w151:=0xa020a020a020a020a020a020a020a02
def w152:=0xace0ace0ace0ace0ace0ace0ace0ace
def w153:=0xb000b000b000b000b000b000b000b00
def w154:=0xb0a0b0a0b0a0b0a0b0a0b0a0b0a0b0a
def w155:=0xc040c040c040c040c040c040c040c04
def w156:=0xc0e0c0e0c0e0c0e0c0e0c0e0c0e0c0e
def w157:=0x13001300130013001300130013001300
def w158:=0x2a002a002a002a002a002a002a002a00
def w159:=0x32323232323232323232323232323232
def w160:=0x3f2a3f2a3f2a3f2a3f2a3f2a3f2a3f2a
def w161:=0x40cc40cc40cc40cc40cc40cc40cc40cc
def w162:=0x444c444c444c444c444c444c444c444c
def w163:=0x44aa44aa44aa44aa44aa44aa44aa44aa
def w164:=0x44cc44cc44cc44cc44cc44cc44cc44cc
def w165:=0x4c004c004c004c004c004c004c004c00
def w166:=0x4ccc4ccc4ccc4ccc4ccc4ccc4ccc4ccc
def w167:=0x4cee4cee4cee4cee4cee4cee4cee4cee
def w168:=0x4cf44cf44cf44cf44cf44cf44cf44cf4
def w169:=0x4f444f444f444f444f444f444f444f44
def w170:=0x50dc50dc50dc50dc50dc50dc50dc50dc
def w171:=0x54545454545454545454545454545454
def w172:=0x55f055f055f055f055f055f055f055f0
def w173:=0x565a565a565a565a565a565a565a565a
def w174:=0x56aa56aa56aa56aa56aa56aa56aa56aa
def w175:=0x595a595a595a595a595a595a595a595a
def w176:=0x59aa59aa59aa59aa59aa59aa59aa59aa
def w177:=0x5c545c545c545c545c545c545c545c54
def w178:=0x70f070f070f070f070f070f070f070f0
def w179:=0x73007300730073007300730073007300
def w180:=0x77707770777077707770777077707770
def w181:=0x80aa80aa80aa80aa80aa80aa80aa80aa
def w182:=0x88008800880088008800880088008800
def w183:=0x88808880888088808880888088808880
def w184:=0x88f888f888f888f888f888f888f888f8
def w185:=0x8c0c8c0c8c0c8c0c8c0c8c0c8c0c8c0c
def w186:=0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
def w187:=0xa0a8a0a8a0a8a0a8a0a8a0a8a0a8a0a8
def w188:=0xa0eca0eca0eca0eca0eca0eca0eca0ec
def w189:=0xa3aaa3aaa3aaa3aaa3aaa3aaa3aaa3aa
def w190:=0xa4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4
def w191:=0xa5a0a5a0a5a0a5a0a5a0a5a0a5a0a5a0
def w192:=0xa5aaa5aaa5aaa5aaa5aaa5aaa5aaa5aa
def w193:=0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w194:=0xaaccaaccaaccaaccaaccaaccaaccaacc
def w195:=0xab00ab00ab00ab00ab00ab00ab00ab00
def w196:=0xac0aac0aac0aac0aac0aac0aac0aac0a
def w197:=0xb300b300b300b300b300b300b300b300
def w198:=0xb3aab3aab3aab3aab3aab3aab3aab3aa
def w199:=0xbbb0bbb0bbb0bbb0bbb0bbb0bbb0bbb0
def w200:=0xc0c4c0c4c0c4c0c4c0c4c0c4c0c4c0c4
def w201:=0xc0eac0eac0eac0eac0eac0eac0eac0ea
def w202:=0xc444c444c444c444c444c444c444c444
def w203:=0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w204:=0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w205:=0xcacacacacacacacacacacacacacacaca
def w206:=0xcc08cc08cc08cc08cc08cc08cc08cc08
def w207:=0xcc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c
def w208:=0xcc88cc88cc88cc88cc88cc88cc88cc88
def w209:=0xccc4ccc4ccc4ccc4ccc4ccc4ccc4ccc4
def w210:=0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w211:=0xd500d500d500d500d500d500d500d500
def w212:=0xd5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0
def w213:=0xdcf0dcf0dcf0dcf0dcf0dcf0dcf0dcf0
def w214:=0xeac0eac0eac0eac0eac0eac0eac0eac0
def w215:=0xec00ec00ec00ec00ec00ec00ec00ec00
def w216:=0xece4ece4ece4ece4ece4ece4ece4ece4
def w217:=0xecececececececececececececececec
def w218:=0xeceeeceeeceeeceeeceeeceeeceeecee
def w219:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def w220:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w221:=0xf302f302f302f302f302f302f302f302
def w222:=0xf400f400f400f400f400f400f400f400
def w223:=0xf444f444f444f444f444f444f444f444
def w224:=0xf7f0f7f0f7f0f7f0f7f0f7f0f7f0f7f0
def w225:=0xf800f800f800f800f800f800f800f800
def w226:=0xf888f888f888f888f888f888f888f888
def w227:=0xfa0afa0afa0afa0afa0afa0afa0afa0a
def w228:=0xfa32fa32fa32fa32fa32fa32fa32fa32
def w229:=0xfaf2faf2faf2faf2faf2faf2faf2faf2
def w230:=0xfbf0fbf0fbf0fbf0fbf0fbf0fbf0fbf0
def w231:=0xfcf4fcf4fcf4fcf4fcf4fcf4fcf4fcf4
def w232:=0xfcf8fcf8fcf8fcf8fcf8fcf8fcf8fcf8
def w233:=0xfcfefcfefcfefcfefcfefcfefcfefcfe
def w234:=0xff08ff08ff08ff08ff08ff08ff08ff08
def w235:=0xff50ff50ff50ff50ff50ff50ff50ff50
def w236:=0xffff0000ffff0000ffff0000ffff0000
def s1_T : Nat := 0x18181818181818181818181818181818
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,9,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RN (RL (4,5)) (RL (4,2))) (RL (4,0))) (RN (RL (4,6)) (RL (3,0)))) (RN (RN (RL (3,2)) (RL (3,7))) (RN (RL (3,1)) (RL (4,1))))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D1 : BTree StP := BL []
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := levelEmpty
noncomputable def s1_G2x0:=[([w0,w217,w1],[3,2,6,5,1]),([w193,w3,w1],[1,2,5,6]),([w0,w3,w220],[1,2,4,3,6]),([w0,w3,w210],[3,4,2,1,5])]
noncomputable def s1_G2x1:=[([w7,w99,w0],[1,2,9]),([w0,w140,w3],[2,1,3,4,5]),([w0,w204,w1],[1,4,3,5,6]),([w3,w142,w1],[1,2,4,6,5]),([w86,w0,w1],[1,2,4,3]),([w85,w3,w1],[1,2,4,3]),([w0,w3,w93],[1,4,3,2,6]),([w159,w0,w1],[3,4,1,2]),([w171,w3,w1],[1,2,3,4]),([w38,w109,w1],[6,5,7]),([w4,w30,w3],[3,4,8])]
noncomputable def s1_D2:=(BN (BL s1_G2x0) (BL s1_G2x1))
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C2x1 : K true s1_T s1_t 1 s1_D1 s1_G2x1 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LN (LL s1_B s1_W s1_I1 s1_C2x0) (LL s1_B s1_W s1_I1 s1_C2x1))
noncomputable def s1_G3x0:=[([w9,w0,w3,w1],[3,4,1,6,2,8,5,0]),([w4,w0,w3,w1],[3,4,2,6,5,1,0]),([w30,w0,w3,w1],[4,3,1,5,2,6,0]),([w0,w3,w1,w14],[4,3,1,8,6,2,5,0]),([w99,w0,w3,w1],[2,1,3,5,4,6,0]),([w0,w3,w1,w18],[1,2,9,3,6,4,5,0]),([w0,w42,w3,w1],[1,2,3,6,9,5,4,0]),([w7,w0,w3,w1],[1,2,4,6,5,3,0]),([w38,w0,w3,w1],[5,6,2,4,3,1,0]),([w0,w3,w109,w1],[6,5,2,4,1,3,0]),([w98,w0,w3,w1],[5,6,1,4,3,2,7,0]),([w45,w0,w3,w1],[5,6,2,3,1,4,7,0])]
noncomputable def s1_D3:=(BL s1_G3x0)
set_option maxHeartbeats 0 in theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
noncomputable def s1_G4x0:=[([w0,w3,w1],[1,2,3,4,5,6,0])]
noncomputable def s1_D4:=(BL s1_G4x0)
theorem s1_C4x0 : K true s1_T s1_t 3 s1_D3 s1_G4x0 = true := rfl
theorem s1_I4 : LevelNT true s1_T 4 s1_D4 := (LL s1_B s1_W s1_I3 s1_C4x0)
theorem s1_L : LowN true s1_R s1_T 5 := lowSearchT s1_B s1_I4 63 (rfl)
def s2_T : Nat := 0x28282828282828282828282828282828
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,8,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (5,4)) (RL (5,2))) (RN (RL (3,1)) (RL (5,1)))) (RN (RN (RL (3,2)) (RL (3,4))) (RN (RL (5,7)) (RL (3,7))))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D0 : BTree StP := BL []
theorem s2_I0 : LevelNT true s2_T 0 s2_D0 := levelEmpty
noncomputable def s2_G1x0:=[([w38,w9],[1,4,2]),([w4,w98],[1,3])]
noncomputable def s2_D1:=(BL s2_G1x0)
theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := rfl
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0:=[([w9,w0,w3],[3,4,1,2,0]),([w4,w0,w3],[4,3,2,1,0]),([w38,w0,w1],[3,4,1,2,5,0]),([w98,w0,w1],[3,4,2,1,6,0])]
noncomputable def s2_D2:=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0:=[([w0,w3,w1],[1,2,3,7,4,8,0])]
noncomputable def s2_D3:=(BL s2_G3x0)
theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0x6060606060606060606060606060606
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,7,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RL (1,0)) (RL (1,4))) (RN (RL (2,6)) (RL (1,3)))) (RN (RN (RL (2,3)) (RL (1,5))) (RL (2,0)))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D0 : BTree StP := BL []
theorem s3_I0 : LevelNT true s3_T 0 s3_D0 := levelEmpty
noncomputable def s3_G1x0:=[([w4,w7],[1,2]),([w14,w18],[1,2])]
noncomputable def s3_D1:=(BL s3_G1x0)
theorem s3_C1x0 : K true s3_T s3_t 0 s3_D0 s3_G1x0 = true := rfl
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := (LL s3_B s3_W s3_I0 s3_C1x0)
noncomputable def s3_G2x0:=[([w4,w3,w1],[4,1,2,5,3,0]),([w3,w1,w14],[4,5,2,1,3,0]),([w0,w1,w18],[1,2,3,6,0]),([w7,w0,w1],[1,2,3,5,0])]
noncomputable def s3_D2:=(BL s3_G2x0)
set_option maxHeartbeats 0 in theorem s3_C2x0 : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_C2x0)
noncomputable def s3_G3x0:=[([w0,w3,w1],[1,4,3,6,2,7,0])]
noncomputable def s3_D3:=(BL s3_G3x0)
theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := rfl
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_C3x0)
theorem s3_L : LowN true s3_R s3_T 4 := lowSearchT s3_B s3_I3 63 (rfl)
def s4_T : Nat := 0x1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := []
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  intro s hs; cases hs
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s4_t : Tabs := (0,8,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RL (1,0)) (RL (4,5))) (RN (RL (3,5)) (RL (1,2)))) (RN (RN (RL (4,6)) (RL (3,7))) (RN (RL (4,0)) (RL (3,2))))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D0 : BTree StP := BL []
theorem s4_I0 : LevelNT true s4_T 0 s4_D0 := levelEmpty
noncomputable def s4_G1x0:=[([w142,w1],[1,2]),([w0,w140],[1,3,2])]
noncomputable def s4_D1:=(BL s4_G1x0)
theorem s4_C1x0 : K true s4_T s4_t 0 s4_D0 s4_G1x0 = true := rfl
theorem s4_I1 : LevelNT true s4_T 1 s4_D1 := (LL s4_B s4_W s4_I0 s4_C1x0)
noncomputable def s4_G2x0:=[([w0,w42,w1],[1,2,3,4,6,0]),([w99,w0,w1],[1,5,3]),([w0,w109,w1],[3,4,1]),([w45,w0,w1],[3,4,7,2,0])]
noncomputable def s4_D2:=(BL s4_G2x0)
set_option maxHeartbeats 0 in theorem s4_C2x0 : K true s4_T s4_t 1 s4_D1 s4_G2x0 = true := rfl
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := (LL s4_B s4_W s4_I1 s4_C2x0)
noncomputable def s4_G3x0:=[([w0,w3,w1],[1,2,4,6,8,5,0])]
noncomputable def s4_D3:=(BL s4_G3x0)
theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LL s4_B s4_W s4_I2 s4_C3x0)
theorem s4_L : LowN true s4_R s4_T 4 := lowSearchT s4_B s4_I3 63 (rfl)
def s5_T : Nat := 0x6a006a006a006a006a006a006a006a0
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,1,9)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,5,[0,2,3]),(0x33333333333333333333333333333333,4,[0,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[3,0,1]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[2,1,3])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s5_B s1_B s1_L rfl,mkSlice (w:=0) s5_B s2_B s2_L rfl,mkSlice (w:=8) s5_B s3_B s3_L rfl,mkSlice (w:=0) s5_B s2_B s2_L rfl,mkSlice (w:=1) s5_B s4_B s4_L rfl,by simp⟩
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (1,[(2,0,2),(2,0,1)]))) (RN (RL (3,[(0,0,1),(0,0,2)])) (RL (0,[(1,1,2),(2,3,0)])))) (RN (RN (RL (1,[(2,0,1)])) (RL (0,[(3,1,2),(2,1,2)]))) (RL (1,[(0,0,2),(0,0,1)])))) (RN (RN (RN (RL (0,[])) (RL (2,[(1,0,2),(1,1,2)]))) (RN (RL (1,[(0,0,1)])) (RL (0,[(3,0,1),(1,3,2)])))) (RN (RN (RL (4,[(3,0,1)])) (RL (0,[(0,1,2),(1,3,0)]))) (RL (4,[(1,0,1)]))))) (RN (RN (RN (RN (RL (3,[])) (RL (0,[(1,1,2)]))) (RN (RL (4,[(0,1,2),(1,3,0)])) (RL (0,[(3,0,2),(2,0,2)])))) (RN (RN (RL (3,[(0,0,1)])) (RL (0,[(1,1,2),(0,3,0)]))) (RL (0,[(2,0,1),(3,3,2)])))) (RN (RN (RN (RL (2,[(2,0,2)])) (RL (0,[(2,0,2)]))) (RN (RL (0,[(2,0,1)])) (RL (0,[(0,0,2),(3,3,1)])))) (RN (RN (RL (2,[(1,1,2)])) (RL (0,[(3,0,1),(3,3,2)]))) (RL (4,[(3,1,2)])))))) (RN (RN (RN (RN (RN (RL (1,[])) (RL (0,[(0,0,1)]))) (RN (RL (4,[(0,1,2)])) (RL (0,[(2,1,2)])))) (RN (RN (RL (1,[(0,0,2)])) (RL (0,[(0,1,2),(3,3,0)]))) (RL (0,[(0,0,2),(1,3,1)])))) (RN (RN (RN (RL (3,[(0,0,2)])) (RL (0,[(1,0,1)]))) (RN (RL (3,[(2,0,1)])) (RL (0,[(1,0,1),(0,0,1)])))) (RN (RN (RL (2,[(2,1,2)])) (RL (0,[(1,0,2)]))) (RL (3,[(2,0,2),(2,0,1)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (0,[(0,1,2)]))) (RN (RL (1,[(2,0,2)])) (RL (0,[(1,0,2),(0,3,1)])))) (RN (RN (RL (2,[(2,0,2),(2,1,2)])) (RL (0,[(3,0,1)]))) (RL (2,[(1,0,2)])))) (RN (RN (RN (RL (3,[(2,0,2)])) (RL (0,[(3,0,2)]))) (RN (RL (0,[(0,0,2)])) (RL (0,[(2,0,1),(1,3,2)])))) (RN (RN (RL (4,[(3,0,1),(3,3,2)])) (RL (0,[(1,0,2),(2,3,1)]))) (RL (0,[(3,1,2)])))))))
def s5_t : Tabs := (56,35,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RN (RN (RN (RL (5,4)) (RL (7,1))) (RL (9,12))) (RN (RL (10,14)) (RL (7,4)))) (RN (RN (RL (10,2)) (RL (7,14))) (RN (RL (7,6)) (RL (9,15))))) (RN (RN (RN (RN (RL (7,3)) (RL (10,12))) (RL (10,3))) (RN (RL (9,13)) (RL (9,3)))) (RN (RN (RL (5,13)) (RL (10,15))) (RN (RL (7,11)) (RL (9,6)))))) (RN (RN (RN (RN (RN (RL (10,8)) (RL (7,13))) (RL (9,0))) (RN (RL (5,1)) (RL (10,0)))) (RN (RN (RL (9,1)) (RL (5,2))) (RN (RL (7,15)) (RL (7,12))))) (RN (RN (RN (RL (9,8)) (RL (5,0))) (RN (RL (10,11)) (RL (5,3)))) (RN (RN (RL (9,11)) (RL (5,6))) (RN (RL (10,6)) (RL (7,2))))))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D0 : BTree StP := BL []
theorem s5_I0 : LevelNT true s5_T 0 s5_D0 := levelEmpty
noncomputable def s5_G1x0:=[([w50,w105],[1,8]),([w0,w196],[1,2,37])]
noncomputable def s5_D1:=(BL s5_G1x0)
theorem s5_C1x0 : K true s5_T s5_t 0 s5_D0 s5_G1x0 = true := rfl
theorem s5_I1 : LevelNT true s5_T 1 s5_D1 := (LL s5_B s5_W s5_I0 s5_C1x0)
noncomputable def s5_G2x0:=[([w25,w21,w17],[8,2,3]),([w4,w10,w52],[2,8,3]),([w40,w13,w41],[1,8,2,3,5]),([w89,w16,w20],[5,7,8]),([w6,w61,w11],[15,4,36]),([w4,w59,w1],[1,8,3]),([w173,w1,w2],[1,6,7,36]),([w65,w49,w2],[1,8,7,2,15]),([w175,w1,w2],[1,5,7,36,39]),([w116,w40,w5],[2,1,15,13,4,47])]
noncomputable def s5_G2x1:=[([w6,w53,w11],[2,8,4]),([w8,w53,w11],[1,4,16,15,2]),([w53,w11],[2,8,4,1]),([w3,w53,w11],[13,4,10,3])]
noncomputable def s5_G2x2:=[([w6,w61],[1,8,4,15]),([w13,w23,w50],[4,2,8,1,37,0]),([w4,w59,w5],[1,8,3,4]),([w27,w6,w90],[2,8,60,65]),([w174,w1,w2],[1,3,9,36,38]),([w27,w0,w139],[1,4,0]),([w10,w52],[1,4,8,2]),([w3,w10,w52],[6,9,13,37]),([w4,w59,w10],[3,4,36]),([w118,w13,w41],[1,2,8,47,65]),([w40,w13,w5],[1,4,8,2,15])]
noncomputable def s5_G2x3:=[([w48,w70,w14],[1,2,68]),([w7,w25,w20],[1,8,2,5,38]),([w40,w13,w0],[8,2,1]),([w40,w13,w3],[13,15,5,2,37]),([w40,w92,w3],[13,37,47]),([w5,w6,w61],[7,4,1,2]),([w24,w16,w20],[2,8,4]),([w176,w1,w2],[1,3,5,15,38,36]),([w83,w21,w17],[9,3,8])]
noncomputable def s5_G2x4:=[([w7,w10,w52],[5,4,2]),([w40,w122,w5],[1,15,13,4,47]),([w87,w16,w20],[7,5,2,1,47]),([w7,w0,w144],[1,8,2,4,5])]
noncomputable def s5_G2x5:=[([w129,w0,w8],[9,3,1,8,2]),([w24,w13,w16],[1,12,38]),([w121,w13,w0],[8,2,1,47]),([w26,w0,w105],[4,3,8,1,0]),([w97,w43,w0],[2,36,4]),([w21,w17,w95],[3,9,1,2,52]),([w6,w61,w2],[1,8,15]),([w97,w0,w39],[2,5,1,36,0])]
noncomputable def s5_G2x6:=[([w25,w14,w17],[8,2,4]),([w4,w59],[1,8,4,3]),([w24,w8,w21],[1,8,2,9,39]),([w13,w25,w17],[1,12,39]),([w13,w134,w0],[1,8,2,47,0]),([w40,w13],[2,8,12,37])]
noncomputable def s5_G2x7:=[([w15,w67,w54],[2,1,60]),([w117,w4,w5],[1,8,3,4]),([w24,w15,w16],[2,8,4]),([w27,w40,w5],[1,4,47]),([w5,w168,w0],[2,1,4,37,40]),([w5,w135,w6],[1,8,5,4,7]),([w27,w4,w84],[2,8,51,65]),([w46,w68,w1],[1,8,2,15,3]),([w27,w50,w39],[2,8,65,0])]
noncomputable def s5_D2:=(BN (BL s5_G2x0) (BN (BN (BL s5_G2x1) (BN (BL s5_G2x2) (BL s5_G2x3))) (BN (BL s5_G2x4) (BN (BL s5_G2x5) (BN (BL s5_G2x6) (BL s5_G2x7))))))
set_option maxHeartbeats 0 in theorem s5_C2x0 : K true s5_T s5_t 1 s5_D1 s5_G2x0 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C2x1 : K true s5_T s5_t 1 s5_D1 s5_G2x1 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C2x2 : K true s5_T s5_t 1 s5_D1 s5_G2x2 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C2x3 : K true s5_T s5_t 1 s5_D1 s5_G2x3 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C2x4 : K true s5_T s5_t 1 s5_D1 s5_G2x4 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C2x5 : K true s5_T s5_t 1 s5_D1 s5_G2x5 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C2x6 : K true s5_T s5_t 1 s5_D1 s5_G2x6 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C2x7 : K true s5_T s5_t 1 s5_D1 s5_G2x7 = true := rfl
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := (LN (LL s5_B s5_W s5_I1 s5_C2x0) (LN (LN (LL s5_B s5_W s5_I1 s5_C2x1) (LN (LL s5_B s5_W s5_I1 s5_C2x2) (LL s5_B s5_W s5_I1 s5_C2x3))) (LN (LL s5_B s5_W s5_I1 s5_C2x4) (LN (LL s5_B s5_W s5_I1 s5_C2x5) (LN (LL s5_B s5_W s5_I1 s5_C2x6) (LL s5_B s5_W s5_I1 s5_C2x7))))))
noncomputable def s5_G3x0:=[([w6,w91,w1,w2],[1,8,11,9,7,5,30]),([w4,w1,w10,w35],[2,8,7,1,3,65,0]),([w4,w1,w94,w2],[8,1,5,6,3,16,20]),([w101,w6,w1,w11],[4,7,1,12,2,16,3,52]),([w76,w0,w1,w10],[4,1,15,11,38]),([w76,w0,w11,w2],[4,1,15,6,38])]
noncomputable def s5_G3x1:=[([w6,w0,w51,w1],[2,9,8,4,15,6,21,3,52]),([w12,w0,w51,w1],[2,9,7,6,4,21,17,3,36]),([w0,w3,w1,w144],[1,9,5,2,15,13,36,37,0]),([w12,w4,w1,w17],[1,6,2,8,7,3,16,47]),([w120,w87,w1,w2],[5,2,1,7,3,6,51,0]),([w6,w8,w51,w1],[4,9,12,60,7,2]),([w15,w51,w1,w2],[2,1,9,4,17,21,15,7]),([w4,w47,w1,w2],[1,8,5,3,4,18,22,47]),([w25,w1,w17],[4,9,2,7,1,12,52,0])]
noncomputable def s5_G3x2:=[([w9,w6,w8,w21],[2,8,1,11,21,3,4]),([w6,w51,w1,w2],[1,8,9,4,17,6,21,52]),([w4,w87,w16,w2],[5,20,8,4,12,2,1,47,0])]
noncomputable def s5_G3x3:=[([w15,w91,w1,w2],[2,1,9,11,5,7,65]),([w15,w9,w16,w2],[2,1,47,5,3,51,6]),([w49,w14,w11,w2],[15,6,9,4,12,16,36]),([w0,w1,w37,w11],[1,16,2,8,52,4,15,3]),([w73,w101,w1,w2],[7,6,2,1,3,0]),([w0,w216,w1,w2],[2,4,13,6,7,37]),([w4,w8,w70,w1],[4,12,9,3,6,1,68,36]),([w0,w61,w11,w2],[4,15,12,6,36,0]),([w49,w6,w8,w1],[1,2,9,4,7,21,3,78,60]),([w0,w1,w10,w36],[1,2,7,8,16,51,4])]
noncomputable def s5_G3x4:=[([w4,w7,w190,w2],[22,5,6,36,37]),([w4,w0,w221,w2],[8,6,5,2,4]),([w4,w1,w63,w2],[5,1,6,7,36,10]),([w12,w4,w5,w18],[2,3,4,1,6,20,5,47]),([w4,w123,w33,w2],[1,5,6,7,36,37])]
noncomputable def s5_G3x5:=[([w4,w0,w10,w58],[2,8,1,4,3,5,7,51]),([w4,w7,w25,w2],[2,1,5,8,11,7,38,0]),([w12,w4,w13,w1],[1,6,2,3,16,36,0]),([w96,w4,w7,w1],[1,6,2,5,10,16,36]),([w6,w0,w213,w1],[8,16,11,2,4]),([w6,w0,w1,w11],[16,8,2,4,15,6,1,3,52]),([w12,w131,w8,w1],[9,4,1,6,2,21,8,3,29]),([w6,w0,w21,w11],[2,8,16,6,1,72,52]),([w73,w65,w0,w2],[7,6,1,12,37,0]),([w116,w5,w41,w0],[1,15,2,13,5,4,3,41,0]),([w32,w6,w1,w11],[1,7,6,52,4,3])]
noncomputable def s5_G3x6:=[([w12,w1,w14,w11],[6,1,2,16,3,36,52]),([w55,w6,w0,w11],[1,2,8,15,16,3,4,52]),([w25,w14,w18,w2],[2,5,8,15,4,0]),([w4,w7,w52,w2],[2,7,6,36,4,0]),([w48,w0,w70,w1],[4,7,14,9,21,3,1,38,0]),([w0,w68,w1,w16],[1,12,7,5,3]),([w25,w3,w72,w2],[13,4,2,9,7,5,8]),([w0,w195,w1,w11],[1,4,6,15,16,3,38,40])]
noncomputable def s5_G3x7:=[([w9,w6,w16,w2],[1,11,2,8,3,7,5,60]),([w0,w1,w21,w17],[1,8,2,7,52,3]),([w31,w0,w1,w10],[1,4,7,39,3]),([w25,w0,w1,w17],[8,9,2,1,6,7,61,52,0]),([w0,w1,w16,w20],[1,7,2,8,65,3]),([w4,w0,w16,w20],[2,8,1,31,11,7,5]),([w49,w1,w146,w2],[6,7,1,8,2,78,0]),([w40,w5,w41,w3],[2,1,15,3,13,5,38,0]),([w0,w1,w16,w111],[4,5,7,1,2,3,51])]
noncomputable def s5_G3x8:=[([w0,w21,w11,w2],[9,1,2,15,8,4,16,72,61]),([w25,w3,w112,w2],[13,4,2,9,7,5,8]),([w9,w6,w3,w81],[2,7,4,1,13,10,8,5,60]),([w25,w3,w1,w20],[1,5,2,15,8,6,16,38,0]),([w0,w16,w36,w2],[2,1,11,7,4,16,36,47,62]),([w49,w71,w1,w2],[6,9,7,2,1,8,37,78,0]),([w89,w1,w145,w2],[5,7,1,8,9,0]),([w65,w0,w11,w2],[1,7,6,12,2,36,37,0])]
noncomputable def s5_G3x9:=[([w30,w6,w3,w11],[4,15,1,13,10,3,60,0]),([w74,w31,w0,w10],[1,12,6,7,3,4,39]),([w12,w14,w11],[3,2,1,6,4,16,54,72,0]),([w12,w8,w14,w11],[4,9,6,1,15,2,0]),([w4,w7,w10,w35],[4,12,1,5,2,68,0]),([w6,w62,w1],[4,1,3,12,7,2,11,16,36]),([w6,w8,w62,w1],[4,3,12,9,7,36]),([w4,w63,w2],[12,10,1,5,6,2,36]),([w30,w6,w8,w11],[4,12,1,9,2,60,0]),([w47,w5,w0,w1],[2,7,4,3,5,18,15,22]),([w12,w3,w14,w11],[3,1,4,16,13,10,38,0]),([w6,w3,w62,w1],[4,10,12,1,5,3,7])]
noncomputable def s5_G3x10:=[([w7,w15,w9,w10],[4,5,1,3,2,7,6,0]),([w49,w6,w1,w11],[7,4,1,16,52,36,60]),([w82,w7,w0,w20],[2,8,1,3,4,5,62,0]),([w103,w78,w0,w1],[4,3,12,6,7,15,5,20,36]),([w4,w7,w23,w2],[2,1,10,4,7,5,8,22]),([w7,w3,w52,w2],[6,14,9,2,37,40,36,0]),([w15,w33,w1,w10],[10,7,2,4,16,5,1,51])]
noncomputable def s5_G3x11:=[([w5,w191,w3,w2],[1,2,17,23,7,6,13,14,38]),([w12,w4,w77,w3],[3,4,2,1,6,13,47]),([w8,w64,w11,w2],[9,4,7,6,15,1,38]),([w24,w3,w1,w111],[13,4,2,3,5,10,8,16]),([w27,w5,w41,w0],[1,4,5,3,41,0])]
noncomputable def s5_G3x12:=[([w56,w0,w16,w2],[1,3,2,4,5]),([w15,w9,w10,w2],[2,1,47,5,6,36]),([w6,w8,w108],[2,4,1,12,7,9,11,21,36]),([w0,w10,w36,w2],[1,3,2,16,8,4,6,5,51]),([w83,w128,w1,w2],[9,3,8,1,5,0]),([w64,w11,w2],[2,3,4,1,16,6]),([w3,w64,w11,w2],[13,4,10,6,15,38]),([w40,w5,w3],[1,5,2,15,13,8,38,0]),([w26,w27,w0,w39],[4,3,5,2,8,1,0]),([w148,w5,w0,w3],[3,8,1,6,16,2,38])]
noncomputable def s5_G3x13:=[([w13,w9,w6,w2],[1,11,2,5,6,36,0]),([w5,w9,w6,w8],[7,2,4,11,5,21,1,8,60]),([w7,w52,w2],[2,12,1,6,7,47,36,0]),([w48,w0,w8,w37],[1,7,3,8,2,17,16,4,39]),([w12,w4,w13,w5],[3,4,6,8,2,5,0]),([w30,w6,w11],[2,8,4,15,52,0]),([w0,w68,w1,w10],[1,3,5,11,12,37,36,0]),([w7,w60,w1,w10],[5,1,7,6,3,4,39]),([w5,w134,w0,w3],[2,1,4,6,15,3,10,13,42,0]),([w26,w27,w43,w0],[1,8,2,16,4,65,0]),([w26,w13,w23,w0],[3,4,16,6,8,2,1,0])]
noncomputable def s5_G3x14:=[([w167,w0,w1,w2],[2,4,13,3,5,15,40,37]),([w5,w135,w0,w2],[4,2,3,9,11,5,7,0]),([w12,w1,w14,w17],[2,3,6,1,7,9,54,52]),([w0,w37,w11,w2],[1,2,8,16,4,54,3]),([w24,w3,w21,w2],[1,9,15,2,5,8,38,0]),([w55,w6,w0,w17],[2,8,9,3,4,61]),([w59,w0,w1,w10],[4,3,11,12,36,0]),([w0,w1,w57,w17],[4,8,1,7,2,9]),([w13,w41,w0],[1,12,3,2,8,5,43,76,0]),([w26,w22,w13,w0],[1,2,8,16,4,47,0]),([w0,w105,w1,w2],[4,3,7,23,19,36,11,6,40,0]),([w156,w23,w0,w2],[3,2,5,7,1])]
noncomputable def s5_G3x15:=[([w15,w9,w3,w10],[7,9,4,5,1,13,0]),([w12,w48,w8,w14],[6,1,8,2,52,54,68,0]),([w13,w0,w1,w37],[1,6,2,3,16,17,4,7,36]),([w32,w8,w1,w37],[3,6,12,17,1,16,2,7,36]),([w24,w19,w1,w20],[8,9,2,3,39,0]),([w4,w47,w0,w2],[2,5,8,4,3,11,6,51]),([w129,w0,w3,w2],[9,1,15,2,3,13,5,37,0]),([w83,w6,w1,w17],[9,6,3,12,36,0]),([w24,w16,w2],[2,3,12,1,5,47,0]),([w24,w0,w16,w2],[2,3,5,1,7,62,47,0]),([w0,w198,w1,w2],[4,3,9,5,6,37,40]),([w26,w5,w132,w0],[4,2,1,15,3,10,6,5,8]),([w76,w5,w0,w3],[4,13,10,6,15,38])]
noncomputable def s5_G3x16:=[([w26,w119,w0,w3],[4,13,2,16,3,10,8,5]),([w26,w133,w0,w3],[3,4,10,1,2,6,5,8]),([w13,w9,w6,w0],[2,7,6,54,1,4]),([w22,w0,w1,w17],[8,2,9,3,4,61]),([w4,w7,w63,w2],[4,6,5,12,36]),([w12,w4,w13,w0],[3,2,51,7,6,1,4]),([w0,w21,w17],[9,3,1,2,8,52,0]),([w23,w0,w1,w17],[3,9,7,2,1]),([w22,w7,w25,w2],[2,8,7,5,38,0]),([w13,w5,w41,w0],[1,4,15,8,2,6,3,43,0]),([w26,w5,w100,w0],[4,2,1,16,3,6,5,13,0]),([w192,w3,w1,w2],[1,2,3,17,7,14,40,36])]
noncomputable def s5_G3x17:=[([w5,w126,w0,w3],[3,6,5,1,8,4,2,13]),([w0,w67,w2,w54],[2,10,4,5,22,3,15,0]),([w0,w14,w17,w29],[1,9,8,2,3,4,5,61,0]),([w22,w0,w16,w2],[8,2,7,5,4,62]),([w0,w16,w20],[2,8,1,5,7,47,0]),([w4,w10,w35],[2,8,3,4,51,0]),([w46,w4,w10,w2],[3,4,1,5,51,68]),([w0,w34,w11,w2],[1,4,3,38,15]),([w6,w0,w21,w17],[2,8,9,3,31,6]),([w5,w0,w1,w94],[4,2,7,5,6,16,3,20]),([w13,w0,w36,w2],[1,3,2,6,16,4,18,7,36]),([w177,w0,w1,w2],[6,4,3,9,5,37,40]),([w102,w0,w1,w10],[1,3,5,6,12,2,15,7]),([w23,w0,w16,w2],[3,2,5,7,1]),([w5,w50,w39,w3],[2,3,4,5,6,1,13,57,0]),([w41,w0,w92,w3],[1,3,13,37,41,0]),([w121,w5,w0,w3],[3,1,2,15,8,5,42,0]),([w189,w0,w1,w2],[3,9,5,6,37,40])]
noncomputable def s5_G3x18:=[([w33,w0,w67,w2],[5,6,2,37,4]),([w7,w0,w20,w29],[1,8,2,10,4,5,62,38,0]),([w31,w0,w10],[1,4,5,11,7,2]),([w7,w0,w36,w54],[1,10,8,2,6,16,4,18,40]),([w7,w0,w10,w36],[1,10,16,7,2,18,4,6,51]),([w75,w0,w36,w2],[1,2,6,16,8,3,38]),([w46,w15,w1,w10],[11,3,4,5,12,16,36]),([w46,w127,w1,w2],[3,8,1,2,15,5,77,0])]
noncomputable def s5_G3x19:=[([w4,w33,w10,w2],[1,11,10,47,4,6]),([w4,w7,w47,w2],[4,5,12,10,2,22,1,47]),([w25,w21,w18,w2],[2,15,8,5,38,0]),([w47,w9,w0,w2],[2,5,3,4,6,22,15,18,40,36]),([w12,w4,w7,w5],[2,10,4,1,22,6,8,5,47]),([w46,w4,w7,w2],[1,2,5,4,10,22,6,77,68]),([w4,w89,w16,w2],[11,5,12,7,36,0]),([w46,w69,w1,w2],[3,5,11,2,1,8,37,77,0]),([w4,w0,w16,w58],[2,8,7,5,4,62]),([w12,w4,w7,w20],[2,8,1,6,22,7,4]),([w60,w1,w10],[3,4,1,2,7,16,11])]
noncomputable def s5_G3x20:=[([w47,w1,w14,w2],[1,2,5,22,3,15,4,18]),([w6,w62,w1,w2],[3,1,11,2,6,36]),([w7,w9,w137,w2],[5,4,2,1,11,22,8,27,6]),([w32,w14,w11,w2],[3,2,1,16,4,15,9,54]),([w0,w110,w11,w2],[1,2,3,12,6,15,9]),([w4,w1,w114,w2],[7,6,1,36,3]),([w4,w3,w63,w2],[4,6,5,12,38,36]),([w122,w5,w41,w0],[1,15,13,41,3,4,10,0]),([w22,w7,w0,w58],[2,8,10,5,4,0])]
noncomputable def s5_G3x21:=[([w24,w66,w3,w1],[4,13,5,2,3,8,16,10]),([w7,w6,w67,w2],[3,1,11,12,4,5,6,36,60]),([w9,w6,w10,w2],[1,11,2,36,51,60]),([w13,w5,w9,w6],[7,4,5,2,8,11,0]),([w12,w13,w1,w14],[6,1,2,51,52,54,47]),([w8,w70,w1,w14],[3,4,12,15,6,1,9,36,0]),([w0,w1,w10,w20],[1,8,3,2,65,4,16,62]),([w4,w0,w10,w20],[2,8,5,11,51,65]),([w4,w3,w10,w35],[4,3,2,1,13,6,9,68,0]),([w0,w34,w8,w11],[1,9,6,4,12,38]),([w30,w6,w11,w2],[2,1,8,3,72,15,0]),([w6,w1,w17,w95],[3,6,9,7,4,1,2,36,52,0]),([w13,w0,w17,w29],[1,12,3,76,38,0]),([w5,w0,w10,w16],[1,5,4,12,7,15,40,37,38]),([w13,w0,w28,w16],[1,12,7,76,38,0])]
noncomputable def s5_G3x22:=[([w0,w61,w2],[2,3,4,6,12,15,54,0]),([w5,w0,w91,w2],[4,2,3,9,11,5,30,7]),([w27,w0,w90,w2],[4,9,3,2,8,15,41,0]),([w27,w43,w9,w2],[2,1,11,6,23,5,15,36,65]),([w8,w1,w53],[2,3,12,1,11,52,36,0]),([w8,w3,w1,w53],[3,1,5,10,2,40,36,39,0]),([w0,w1,w37,w17],[1,2,3,52,4,36,16,61]),([w4,w13,w6,w0],[2,3,6,36,7,60,47]),([w4,w5,w0,w10],[8,5,2,51,4,6]),([w4,w13,w39,w2],[3,6,2,17,4,9,1,51,47]),([w0,w34,w3,w11],[1,15,3,4,13,10,37,38]),([w22,w55,w0,w8],[2,8,9,3,4,0]),([w5,w6,w0,w11],[16,3,8,2,54,4]),([w74,w0,w114,w2],[4,6,3,9,10,1,19,7,36]),([w7,w33,w36,w2],[12,10,6,2,16,1,18,36]),([w97,w5,w0],[3,2,5,12,1,43,76,0])]
noncomputable def s5_G3x23:=[([w4,w0,w10,w2],[8,2,5,4,3,11,1,6,51]),([w22,w13,w9,w2],[2,8,1,11,6,23,5,7,47]),([w0,w80,w1,w37],[1,2,16,6,10,8,15,39]),([w78,w0,w34,w11],[1,12,3,15,4,7,6,38]),([w6,w8,w1,w53],[2,3,11,36,4,0]),([w6,w8,w108,w2],[1,11,2,6,9,5,36]),([w13,w6,w39,w1],[3,7,2,5,18,4,1,54,60]),([w59,w5,w0,w1],[2,7,4,3,19,18,15,0]),([w5,w0,w17,w11],[1,9,4,7,15,3,12,40,38]),([w79,w1,w113,w2],[11,3,2,1,6,0]),([w13,w5,w50,w0],[2,8,6,5,3,1,4,0])]
noncomputable def s5_G3x24:=[([w4,w5,w84,w3],[2,3,6,8,1,13,39,57,36,0]),([w0,w34,w11],[1,4,16,6,2,3]),([w31,w0,w3,w10],[1,3,7,4,13,39,37]),([w5,w23,w50,w3],[3,4,2,6,5,13,1,0]),([w118,w5,w41,w3],[2,1,15,13,6,10,3,42,0])]
noncomputable def s5_G3x25:=[([w13,w9,w6],[7,2,11,1,60,52,36,0]),([w5,w6,w90,w3],[2,7,11,8,1,13,57,36,0]),([w7,w15,w67,w2],[3,1,12,4,7,5,6,36,0]),([w0,w8,w37,w11],[1,7,16,3,4,17,2,6,54]),([w12,w4,w13],[4,3,2,1,6,68,36,47,0]),([w96,w4,w7],[1,4,2,10,5,12,6,22,36]),([w4,w10,w113,w2],[3,4,1,12,2,6,5,51]),([w24,w6,w8,w1],[1,8,3,2,6,16,39,0]),([w88,w0,w8,w21],[2,8,9,3,7,61,0]),([w0,w8,w28,w21],[1,8,2,7,3,9,39,61,0]),([w59,w0,w1],[2,7,4,11,12,3,51,0]),([w12,w27,w43,w1],[1,2,6,19,11,16,65,36]),([w65,w0,w17,w2],[1,12,3,9,7]),([w5,w0,w139,w3],[1,2,4,15,6,13,10,3,0]),([w27,w5,w50,w0],[2,8,5,6,3,1,4,0]),([w13,w76,w5,w0],[1,12,3,15,41,4])]
noncomputable def s5_G3x26:=[([w12,w13,w9,w0],[6,7,2,51,60,54,47]),([w7,w15,w9,w54],[8,2,1,47,51,60,0]),([w0,w16,w20,w2],[2,3,1,47,5]),([w12,w4,w1,w11],[1,6,2,54,36,47]),([w147,w5,w3,w1],[1,2,18,19,3,13,11,10,39]),([w32,w0,w70,w1],[9,2,7,3,4]),([w0,w112,w17,w2],[4,3,9,1,2,15,54]),([w136,w1,w95,w2],[3,2,1,9,8,7,54,0]),([w154,w0,w10,w2],[1,4,3,11,6]),([w22,w24,w8,w1],[2,8,9,3,39,0]),([w40,w5,w0,w3],[2,5,8,15,1,0]),([w76,w5,w0],[3,2,6,16,4,1]),([w23,w0,w215,w1],[7,2,3,9,1])]
noncomputable def s5_G3x27:=[([w5,w19,w9,w6],[2,4,14,5,11,30,1,60]),([w27,w5,w9,w6],[4,7,60,0]),([w13,w15,w9,w2],[2,1,54,47,51,60]),([w15,w9,w10],[2,7,4,5,11,1,65,51,0]),([w5,w0,w51,w2],[4,8,3,9,17,15,1,21,7]),([w5,w0,w61,w2],[2,3,4,23,17,15,7,0]),([w1,w14,w94,w2],[1,2,5,6,9,3,72]),([w4,w5,w0,w17],[6,9,8,2,4]),([w4,w13,w23,w2],[4,3,1,2,8,23,5,6,47]),([w163,w6,w8,w1],[11,9,19,36,37]),([w5,w6,w0,w16],[5,11,2,8,4]),([w7,w31,w0,w10],[5,1,12,6,7,4,37,39]),([w27,w84,w0,w1],[4,5,7,2,8,3,49,0]),([w117,w5,w0,w1],[2,7,4,3,5,6,16,0]),([w15,w0,w28,w16],[5,1,7,2,8,4,9,62,0]),([w24,w19,w15,w1],[8,3,2,1,4,16,5,39,0]),([w79,w0,w68,w1],[11,3,1,12,37,0]),([w60,w3,w1,w10],[13,4,3,6,10,2,7,39]),([w13,w41,w0,w3],[1,3,13,5,15,16,2,37,0])]
noncomputable def s5_G3x28:=[([w12,w27,w4,w5],[3,4,47,0]),([w103,w6,w1,w2],[2,3,11,1,14,36]),([w0,w21,w17,w2],[9,3,1,8,2,15,72]),([w23,w6,w8,w1],[1,2,9,7,3,4,19,8]),([w32,w6,w143,w1],[1,8,3,11,37]),([w13,w23,w6,w1],[4,7,1,19,2,8,16,3,60]),([w12,w22,w13,w1],[1,2,8,6,19,3,11,16,47]),([w5,w0,w10,w11],[1,4,15,3,41,37])]
noncomputable def s5_D3:=(BN (BN (BN (BN (BN (BL s5_G3x0) (BL s5_G3x1)) (BN (BL s5_G3x2) (BL s5_G3x3))) (BL s5_G3x4)) (BN (BN (BL s5_G3x5) (BL s5_G3x6)) (BN (BL s5_G3x7) (BL s5_G3x8)))) (BN (BN (BN (BL s5_G3x9) (BL s5_G3x10)) (BN (BN (BN (BL s5_G3x11) (BL s5_G3x12)) (BN (BL s5_G3x13) (BL s5_G3x14))) (BN (BN (BL s5_G3x15) (BL s5_G3x16)) (BN (BL s5_G3x17) (BL s5_G3x18))))) (BN (BN (BL s5_G3x19) (BL s5_G3x20)) (BN (BN (BN (BL s5_G3x21) (BL s5_G3x22)) (BN (BL s5_G3x23) (BL s5_G3x24))) (BN (BN (BL s5_G3x25) (BL s5_G3x26)) (BN (BL s5_G3x27) (BL s5_G3x28)))))))
set_option maxHeartbeats 0 in theorem s5_C3x0 : K true s5_T s5_t 2 s5_D2 s5_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C3x1 : K true s5_T s5_t 2 s5_D2 s5_G3x1 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C3x2 : K true s5_T s5_t 2 s5_D2 s5_G3x2 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C3x3 : K true s5_T s5_t 2 s5_D2 s5_G3x3 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C3x4 : K true s5_T s5_t 2 s5_D2 s5_G3x4 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C3x5 : K true s5_T s5_t 2 s5_D2 s5_G3x5 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C3x6 : K true s5_T s5_t 2 s5_D2 s5_G3x6 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C3x7 : K true s5_T s5_t 2 s5_D2 s5_G3x7 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C3x8 : K true s5_T s5_t 2 s5_D2 s5_G3x8 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C3x9 : K true s5_T s5_t 2 s5_D2 s5_G3x9 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C3x10 : K true s5_T s5_t 2 s5_D2 s5_G3x10 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C3x11 : K true s5_T s5_t 2 s5_D2 s5_G3x11 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C3x12 : K true s5_T s5_t 2 s5_D2 s5_G3x12 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C3x13 : K true s5_T s5_t 2 s5_D2 s5_G3x13 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C3x14 : K true s5_T s5_t 2 s5_D2 s5_G3x14 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C3x15 : K true s5_T s5_t 2 s5_D2 s5_G3x15 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C3x16 : K true s5_T s5_t 2 s5_D2 s5_G3x16 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C3x17 : K true s5_T s5_t 2 s5_D2 s5_G3x17 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C3x18 : K true s5_T s5_t 2 s5_D2 s5_G3x18 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C3x19 : K true s5_T s5_t 2 s5_D2 s5_G3x19 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C3x20 : K true s5_T s5_t 2 s5_D2 s5_G3x20 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C3x21 : K true s5_T s5_t 2 s5_D2 s5_G3x21 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C3x22 : K true s5_T s5_t 2 s5_D2 s5_G3x22 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C3x23 : K true s5_T s5_t 2 s5_D2 s5_G3x23 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C3x24 : K true s5_T s5_t 2 s5_D2 s5_G3x24 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C3x25 : K true s5_T s5_t 2 s5_D2 s5_G3x25 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C3x26 : K true s5_T s5_t 2 s5_D2 s5_G3x26 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C3x27 : K true s5_T s5_t 2 s5_D2 s5_G3x27 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C3x28 : K true s5_T s5_t 2 s5_D2 s5_G3x28 = true := rfl
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := (LN (LN (LN (LN (LN (LL s5_B s5_W s5_I2 s5_C3x0) (LL s5_B s5_W s5_I2 s5_C3x1)) (LN (LL s5_B s5_W s5_I2 s5_C3x2) (LL s5_B s5_W s5_I2 s5_C3x3))) (LL s5_B s5_W s5_I2 s5_C3x4)) (LN (LN (LL s5_B s5_W s5_I2 s5_C3x5) (LL s5_B s5_W s5_I2 s5_C3x6)) (LN (LL s5_B s5_W s5_I2 s5_C3x7) (LL s5_B s5_W s5_I2 s5_C3x8)))) (LN (LN (LN (LL s5_B s5_W s5_I2 s5_C3x9) (LL s5_B s5_W s5_I2 s5_C3x10)) (LN (LN (LN (LL s5_B s5_W s5_I2 s5_C3x11) (LL s5_B s5_W s5_I2 s5_C3x12)) (LN (LL s5_B s5_W s5_I2 s5_C3x13) (LL s5_B s5_W s5_I2 s5_C3x14))) (LN (LN (LL s5_B s5_W s5_I2 s5_C3x15) (LL s5_B s5_W s5_I2 s5_C3x16)) (LN (LL s5_B s5_W s5_I2 s5_C3x17) (LL s5_B s5_W s5_I2 s5_C3x18))))) (LN (LN (LL s5_B s5_W s5_I2 s5_C3x19) (LL s5_B s5_W s5_I2 s5_C3x20)) (LN (LN (LN (LL s5_B s5_W s5_I2 s5_C3x21) (LL s5_B s5_W s5_I2 s5_C3x22)) (LN (LL s5_B s5_W s5_I2 s5_C3x23) (LL s5_B s5_W s5_I2 s5_C3x24))) (LN (LN (LL s5_B s5_W s5_I2 s5_C3x25) (LL s5_B s5_W s5_I2 s5_C3x26)) (LN (LL s5_B s5_W s5_I2 s5_C3x27) (LL s5_B s5_W s5_I2 s5_C3x28)))))))
noncomputable def s5_G4x0:=[([w4,w0,w8,w1,w2],[8,7,2,6,9,1,4,3,20,5,42,44]),([w0,w3,w1,w37,w29],[1,2,16,11,8,5,3,6,38,39,36,0]),([w4,w5,w0,w3,w58],[2,9,6,8,7,4,3,5,14,38]),([w82,w0,w3,w1,w20],[2,13,9,15,8,6,3,5,62,39,0]),([w4,w13,w0,w1,w2],[7,2,6,1,36,4,3,9,5,41,0]),([w73,w0,w8,w1,w2],[1,12,9,6,7,4,8,3,2,5,44]),([w4,w32,w8,w1,w2],[1,12,9,7,6,2,3,20,44,5,36,42]),([w49,w0,w8,w1,w2],[9,6,2,7,4,1,17,56,5,41,0]),([w131,w0,w8,w1,w2],[9,8,7,2,6,1,4,3,20,29,5,37,0])]
noncomputable def s5_G4x1:=[([w9,w6,w3,w21,w2],[2,1,11,8,5,13,3,7,16,38,36,0]),([w9,w0,w107,w1,w2],[6,2,7,4,9,5,1,3,17,56,36,0]),([w9,w104,w3,w1,w2],[2,4,5,7,13,9,3,8,17,56]),([w0,w14,w18,w2,w29],[2,1,15,3,8,72,16,38,61,54,0]),([w4,w0,w3,w1,w111],[5,2,7,1,9,4,62,3,20,44,39]),([w4,w0,w107,w1,w2],[8,5,6,2,9,4,3,1,20,7,44]),([w4,w8,w71,w1,w2],[7,9,8,6,1,12,4,3,2,14,44,41,42]),([w73,w0,w3,w1,w2],[6,2,5,9,1,4,3,13,20,7,44,40]),([w4,w32,w3,w1,w2],[1,5,2,6,9,12,3,44,7,38,36]),([w55,w6,w0,w8,w1],[2,1,8,11,52,7,3,4,45,0]),([w7,w6,w0,w1,w29],[2,1,8,5,7,46,16,4,6,10,45,48]),([w48,w6,w0,w8,w1],[7,1,6,8,2,9,52,3,4,29,0]),([w0,w1,w17,w11,w2],[4,1,9,12,41,3,7,37,40,0]),([w0,w1,w10,w16,w2],[4,1,11,12,43,3,7,40,37,0]),([w65,w0,w8,w1,w2],[1,12,8,7,6,2,3,14,44,0]),([w49,w0,w3,w1,w2],[6,2,9,7,4,5,1,17,56,38,78])]
noncomputable def s5_G4x2:=[([w9,w6,w8,w1,w2],[1,9,2,4,39,3,17,6,5,36,52,0]),([w22,w0,w3,w1,w58],[2,9,8,7,5,4,11,1,20,0]),([w82,w4,w7,w0,w2],[2,8,5,7,10,6,4,11,58,44,0]),([w7,w31,w0,w1,w2],[1,6,4,2,7,64,10,37,0]),([w0,w1,w17,w29],[4,9,2,7,1,6,12,50,3,5,41,85,0]),([w9,w0,w3,w21,w2],[2,7,5,8,9,1,11,3,36,61]),([w0,w91,w1,w2],[2,12,9,5,7,11,4,43,40,37,0]),([w4,w23,w3,w1,w2],[1,2,5,7,4,9,8,3,18,13,36,0]),([w4,w0,w3,w21,w2],[2,5,8,9,7,11,17,15,36]),([w12,w4,w5,w3,w1],[2,1,5,8,38,6,13,3,16,36,0])]
noncomputable def s5_G4x3:=[([w4,w19,w0,w1,w20],[2,8,9,1,14,5,3,20,65,39,0]),([w172,w6,w0,w3,w1],[8,11,16,2,39]),([w7,w25,w0,w1,w2],[7,5,8,2,11,9,1,10,46,0]),([w7,w25,w3,w1,w2],[12,1,7,5,2,9,11,78]),([w126,w0,w3,w1,w2],[1,8,4,9,6,11,5,13,38,37,0]),([w0,w1,w10,w29],[4,1,16,2,7,5,49,15,3,6,51,43,0]),([w0,w3,w1,w10,w29],[1,11,15,4,5,13,3,6,38,39,37,0]),([w101,w0,w1,w11,w2],[6,9,4,7,54,1,2,3,41,0])]
noncomputable def s5_G4x4:=[([w19,w15,w9,w1,w2],[2,9,1,4,14,6,17,5,3,42,36,65,0]),([w0,w51,w1,w2],[2,4,9,6,7,12,41,37,17,21,54,56,40,0]),([w0,w3,w51,w1,w2],[4,9,6,14,12,56,17,21,40]),([w0,w3,w141,w1,w2],[1,12,9,6,8,7,29,37,91,36]),([w0,w1,w231,w2],[4,1,5,7,2,9,6,54,50,37])]
noncomputable def s5_G4x5:=[([w26,w66,w0,w3,w1],[4,13,2,9,7,14,3,8,11,37,39,38,0]),([w9,w6,w8,w1],[4,2,7,1,9,52,12,21,3,36,39,60,0]),([w44,w9,w6,w3,w1],[13,9,1,4,2,7,14,16,3,8,52,60,0]),([w12,w9,w0,w8,w1],[2,7,6,9,4,14,3,17,52,42,55,36,0]),([w3,w1,w52,w2],[2,9,6,14,57,8,42,37,40,36,0]),([w0,w8,w51,w1,w2],[4,9,12,6,7,56,17,14,38,0]),([w0,w3,w1,w20,w29],[1,2,9,15,8,6,3,5,39,38,62,0]),([w12,w4,w8,w3,w1],[6,13,4,12,9,68,14,3,2]),([w12,w4,w0,w8,w1],[2,6,7,8,9,1,14,4,3,53,0]),([w0,w8,w141,w1,w2],[1,12,9,6,7,44,2,91]),([w87,w0,w1,w16,w2],[5,7,11,12,1,69,3,43,36,0])]
noncomputable def s5_G4x6:=[([w188,w0,w3,w1,w2],[4,13,2,3,14,6,56,40]),([w22,w0,w1,w18,w2],[1,2,7,8,5,4,6,9,3,10,61,0]),([w4,w0,w209,w1,w2],[2,5,6,9,1,4,10,20,7,44,40,36]),([w4,w7,w1,w2,w35],[2,7,6,1,10,4,57,9,5,36,0]),([w152,w0,w3,w1,w2],[6,1,9,2,3,13,5,33,26,40,37,42]),([w0,w21,w18,w2],[9,1,2,15,8,5,3,61,72,46,0]),([w7,w0,w1,w21,w2],[1,7,5,8,2,46,10,61]),([w23,w0,w1,w18,w2],[5,7,2,3,9,8,1,10,40,0])]
noncomputable def s5_G4x7:=[([w4,w0,w3,w1,w234],[8,5,6,2,9,4,10,1,20,7,44]),([w4,w0,w206,w1,w2],[8,7,6,2,1,9,4,10,20,5,42,44]),([w4,w7,w123,w0,w2],[5,6,44,7,12,2,40,36,38,0]),([w151,w0,w3,w1,w2],[5,2,6,9,3,4,10,1,13,44,40]),([w187,w0,w3,w1,w2],[2,3,9,5,6,8,1,38,56,39])]
noncomputable def s5_G4x8:=[([w0,w1,w16,w14,w2],[7,5,2,1,17,11,36,4,3,58]),([w12,w4,w7,w1,w2],[1,5,2,4,38,6,10,18,9,36,47,0]),([w6,w0,w21,w18,w2],[2,8,9,3,5,15,1,19,72,38,0]),([w6,w0,w3,w1,w81],[8,3,5,2,7,6,1,45,39,36,0]),([w4,w7,w69,w1,w2],[5,6,1,12,7,4,10,2,22,37,38,0])]
noncomputable def s5_G4x9:=[([w4,w7,w0,w2,w29],[2,7,8,11,1,10,16,38,48,44,58,47,0]),([w5,w6,w0,w1,w18],[5,1,7,2,8,46,19,16,4,10,45]),([w31,w0,w18,w2],[1,4,3,7,6,64,9,50,37,48]),([w25,w3,w1,w14,w2],[2,7,5,8,11,1,4,9,36,0])]
noncomputable def s5_G4x10:=[([w9,w0,w3,w72,w2],[6,2,4,7,89,1,10,5,8,37]),([w4,w0,w3,w72,w2],[6,9,5,2,3,1,4,13,20,8,7,37]),([w0,w3,w72,w2,w29],[1,2,9,4,3,7,13,8,15,16,6,37,0]),([w12,w1,w14,w18,w2],[2,5,1,3,6,9,10,72,18,36,46,0]),([w55,w6,w0,w18,w2],[2,9,3,8,5,1,10,4,6,19,61,0]),([w0,w1,w114,w2],[4,9,6,7,64,50,12,19,37,0]),([w0,w1,w57,w18,w2],[4,1,7,5,9,10,39,37,40,0]),([w4,w33,w3,w1,w2],[5,1,2,6,9,12,36,10,7,44]),([w12,w5,w0,w1,w18],[4,8,3,7,5,6,1,18,16,2,10,38,55,0]),([w7,w0,w1,w36,w2],[1,6,2,7,57,36,9,18,10,0]),([w0,w1,w11,w146,w2],[7,1,6,12,4,3,2,36,70,50,0]),([w0,w1,w16,w145,w2],[5,7,4,1,12,3,58,36,0])]
noncomputable def s5_G4x11:=[([w26,w0,w3,w72,w2],[4,13,2,9,6,3,10,15,8,5,37,0]),([w0,w1,w37,w18,w2],[1,2,3,5,8,46,4,19,10,16,6,61,0]),([w4,w0,w1,w10,w2],[8,5,2,1,4,3,16,6,43,58,49,0]),([w6,w0,w8,w1,w21],[2,8,11,1,7,6,3,63,39,52,0])]
noncomputable def s5_G4x12:=[([w9,w0,w3,w81,w2],[2,6,14,4,9,1,3,10,8,56,36,0]),([w12,w4,w8,w1],[1,6,2,4,9,8,12,42,14,3,53,68,0]),([w4,w0,w3,w81,w2],[8,9,6,2,14,1,4,36,42,44]),([w4,w0,w80,w1,w2],[8,7,2,6,9,1,4,10,20,5,42,44]),([w6,w0,w1,w11],[6,7,1,16,2,8,4,3,50,52,54,45,0]),([w6,w0,w8,w1,w11],[6,1,7,9,4,21,16,2,70,45,53,0]),([w12,w0,w1,w11],[7,6,4,16,2,12,50,54,1,3,55,0]),([w12,w0,w8,w1,w11],[4,6,7,12,9,1,14,16,2,55,0])]
noncomputable def s5_G4x13:=[([w180,w0,w3,w1,w2],[9,1,2,3,7,14,24,4,11,40,36]),([w0,w106,w3,w1,w29],[4,8,13,16,11,5,2,6,3,39,36,37]),([w6,w0,w3,w1,w11],[14,6,1,16,5,13,45,4,36,0]),([w12,w0,w3,w1,w11],[14,6,4,12,16,5,55,1,0]),([w183,w25,w3,w1,w2],[9,5,14,11,2,8,24,1,7,40,46,0]),([w162,w25,w3,w1,w2],[11,7,5,9,2,8,25,40,37])]
noncomputable def s5_G4x14:=[([w0,w1,w20,w18,w2],[1,9,3,2,8,6,4,18,10,5,38,62]),([w4,w5,w0,w18,w2],[2,3,1,9,7,8,64,38,50,44,0]),([w4,w0,w1,w17,w2],[8,6,2,9,1,4,3,20,5,50,44,0]),([w0,w1,w232,w2],[4,1,6,7,9,3,64,37,40,39]),([w74,w31,w0,w1,w2],[1,6,4,7,2,64,10,0]),([w12,w48,w0,w8,w1],[4,7,6,8,9,1,3,2,29,53,50,0]),([w184,w0,w3,w1,w2],[1,2,4,3,11,6,13,5,37,39]),([w9,w6,w8,w3,w1],[4,1,9,12,5,13,7,21,3,2,60]),([w9,w6,w0,w8,w1],[2,6,7,53,9,1,4,45,0]),([w4,w6,w0,w8,w1],[2,8,7,6,9,3,1,20,52,42,0])]
noncomputable def s5_G4x15:=[([w19,w9,w6,w1,w2],[1,9,2,4,5,3,17,14,39,36,52,0]),([w4,w0,w205,w3,w2],[2,6,5,8,38]),([w6,w0,w1,w16,w2],[11,2,8,5,1,4,7,19,3,43,45,0]),([w15,w9,w8,w1,w2],[2,9,1,4,6,7,17,3,14,42,36,52,0]),([w0,w8,w1,w36,w2],[1,2,6,7,8,9,23,4,18,14,3,39,0]),([w5,w0,w1,w11,w2],[1,4,7,41,9,3,40])]
noncomputable def s5_G4x16:=[([w0,w3,w1,w224,w2],[1,2,7,4,9,13,12,39,11,14,3,16,37]),([w13,w0,w1,w16,w2],[1,12,7,5,3,11,6,70,37,0]),([w0,w3,w1,w230,w2],[1,8,7,4,11,61,3,15,39,36,37]),([w9,w0,w16,w2],[7,5,2,12,4,11,43,1,3,36,58,79,56,0]),([w0,w1,w14,w11,w2],[6,2,1,7,41,36,9,3,50,0]),([w4,w7,w0,w2,w58],[2,1,8,6,47,4,10,5,44,0]),([w4,w0,w16,w2],[2,5,7,11,1,36,69,47,43,44,0]),([w19,w0,w1,w21,w2],[1,8,14,5,2,11,7,17,4,3,61,39]),([w15,w0,w1,w11,w2],[9,2,54,7,6,4,1,18,3,0]),([w7,w25,w1,w2],[12,1,7,5,2,11,8,49,9,46,78,0])]
noncomputable def s5_G4x17:=[([w38,w25,w3,w1,w2],[9,5,1,14,2,11,40,8,7,46,0]),([w0,w199,w3,w1,w2],[1,8,11,7,5,9,25,39,40,37]),([w45,w25,w3,w1,w2],[11,7,5,9,13,2,37,40]),([w0,w3,w1,w21,w2],[1,7,5,11,13,61,17,3,37,39,36]),([w4,w7,w33,w1,w2],[5,6,12,1,7,37,10,9,38,36]),([w6,w0,w1,w11,w2],[9,2,8,1,4,6,21,3,16,59,41,50,0]),([w0,w8,w1,w21,w2],[1,8,7,2,11,17,4,63,5,3,53,0]),([w60,w1,w18,w2],[1,4,6,3,9,2,84,57,10,64,50]),([w7,w0,w1,w10,w29],[1,12,5,7,15,4,10,6,37,38,39,0]),([w5,w0,w1,w16,w2],[1,4,2,7,43,11,8,3,37])]
noncomputable def s5_G4x18:=[([w4,w0,w3,w227,w2],[2,5,6,8,38]),([w115,w31,w0,w2],[6,1,4,7,2,9,3,48,50,83,64]),([w19,w0,w1,w36,w2],[1,2,14,9,8,6,23,4,42,3,16,62,0]),([w15,w0,w1,w16,w2],[11,2,1,7,51,4,5,3,43,49,0]),([w0,w1,w11,w2],[4,1,6,7,9,2,50,54,37,0]),([w32,w0,w1,w11,w2],[6,9,2,12,7,14,53,37,41,50,0]),([w22,w25,w3,w1,w2],[2,7,5,8,9,11,1,3,36,0]),([w12,w4,w3,w1,w20],[2,1,6,8,9,13,7,3,5,39,36,0]),([w0,w71,w1,w11,w2],[7,9,12,6,2,54,21,35,37,41,70,50,0])]
noncomputable def s5_G4x19:=[([w7,w9,w33,w0,w2],[5,7,2,12,56,44,36,0]),([w7,w0,w1,w20,w2],[1,8,10,2,6,3,57,4,18,5,48,0]),([w30,w6,w8,w1],[2,4,11,52,12,1,3,9,36,0]),([w44,w30,w6,w3,w1],[3,2,13,10,1,8,14,9,7,4,52,63]),([w7,w5,w6,w0,w1],[5,2,8,1,7,46,3,19,11,4,45]),([w7,w0,w1,w10,w35],[4,10,12,5,3,1,7,6,55,39,0]),([w7,w15,w0,w1,w54],[10,1,2,8,7,9,4,5,18,6,51,45,0]),([w0,w69,w1,w10,w2],[3,12,5,11,2,22,51,37,49,43,71,0]),([w0,w3,w1,w229,w2],[1,6,5,10,13,61,17,37,3,15,36]),([w7,w6,w69,w1,w2],[5,11,8,10,1,12,2,3,4,6,45,46,49]),([w74,w31,w0,w2],[1,12,6,2,10,7,49,48,83,0])]
noncomputable def s5_G4x20:=[([w15,w33,w3,w1,w2],[2,9,10,1,6,4,12,5,14,37,36,39]),([w7,w5,w0,w1,w54],[1,4,8,7,5,2,43,11,6,37,50]),([w86,w6,w0,w1,w2],[8,10,9,2,5,11,4,6,19,1,45]),([w4,w1,w18,w2,w35],[2,7,6,1,3,4,57,5,48,0]),([w4,w7,w2,w35],[2,4,7,47,12,6,1,5,36,0]),([w33,w6,w3,w1,w2],[1,11,2,10,12,9,5,6,45,39,36]),([w31,w0,w200,w3,w2],[1,6,14,13,4,2,28,10,40,48]),([w7,w130,w0,w1,w2],[1,12,6,5,7,9,38,40,36])]
noncomputable def s5_G4x21:=[([w33,w3,w1,w14,w2],[6,2,5,10,1,89,4,9,7,37]),([w4,w3,w1,w52,w2],[2,7,6,8,9,36,14,0]),([w4,w7,w0,w2],[2,5,6,48,10,11,1,44,38,47,0]),([w7,w15,w9,w2],[2,6,7,4,12,11,1,48,3,5,57,46,0]),([w22,w4,w7,w0,w2],[2,8,5,7,11,6,10,46,0]),([w12,w4,w42,w3,w2],[1,5,13,10,2,4,6,3,8,47,68,0]),([w12,w4,w7,w3,w2],[4,1,5,12,9,13,10,32,6,2,68]),([w12,w4,w7,w0,w2],[2,11,10,5,48,1,4,44,0]),([w160,w0,w3,w1,w2],[2,13,4,10,6,14,28,36,37,40]),([w12,w86,w0,w1,w2],[10,9,2,5,4,1,6,18,55,36,0]),([w7,w0,w1,w37,w2],[1,2,10,11,8,5,3,17,4,19,6,38,0]),([w12,w85,w3,w1,w2],[2,4,9,10,13,5,6,8,18,55])]
noncomputable def s5_G4x22:=[([w24,w38,w3,w1,w2],[4,3,6,10,5,40,1,8,15,42,0]),([w24,w45,w3,w1,w2],[9,10,6,5,4,13,2,8,40]),([w4,w5,w0,w3,w2],[2,3,1,9,7,8,42,14,38,36,44]),([w5,w15,w9,w3,w2],[2,9,13,8,7,11,6,1,14,36,42,46,0]),([w5,w0,w90,w3,w2],[4,2,7,10,11,23,38,8,3,14,39,0]),([w43,w5,w9,w3,w2],[8,13,2,7,9,11,17,6,1,14,46,57,0]),([w22,w0,w3,w1,w20],[2,8,9,10,1,18,15,7,5,40]),([w6,w0,w3,w1,w20],[2,3,8,5,9,6,18,15,36,10]),([w12,w0,w3,w1,w20],[2,3,9,8,4,1,6,7,5,10,62,36]),([w12,w4,w5,w3],[3,4,2,1,5,13,8,42,6,68,38,36,0]),([w4,w77,w0,w3,w2],[3,11,1,9,14,13,44,38,36,0]),([w30,w6,w8,w3,w1],[4,5,3,1,12,13,10,9,7,2,0]),([w7,w47,w0,w1,w2],[4,5,12,10,11,55,3,18,39,0]),([w5,w0,w3,w36,w2],[1,2,3,9,7,8,6,38,14,36,42,0]),([w0,w8,w28,w11,w2],[1,12,9,3,4,15,11,7,37,39,38,0]),([w150,w24,w3,w1,w2],[3,6,10,5,4,8,24,2,1,15,40,42,0]),([w24,w202,w3,w1,w2],[9,10,6,5,8,25,4,2,40]),([w26,w27,w5,w0],[1,4,3,8,2,5,43,15,6,76,41,0]),([w23,w0,w218,w1,w2],[9,5,3,7,2,8,13,37,0])]
noncomputable def s5_G4x23:=[([w13,w9,w0,w2],[7,4,2,11,3,56,41,5,1,36,43,44,0]),([w22,w23,w3,w1,w2],[2,13,9,10,8,7,5,17,18,1,40]),([w22,w0,w3,w21,w2],[2,8,7,5,9,3,17,15,40]),([w4,w5,w0,w8,w2],[3,1,8,9,2,7,4,23,6,42,14,44]),([w4,w19,w0,w28,w2],[2,1,8,3,9,42,4,11,6,14,66,0]),([w124,w0,w34,w1,w2],[1,4,11,3,5,41]),([w19,w0,w34,w1,w2],[1,4,11,3,2,5,41,40]),([w23,w6,w3,w1,w2],[1,2,3,4,5,36,13,8,17,7,10,16,0]),([w7,w0,w138,w1,w2],[1,12,5,11,10,45,2,90]),([w0,w28,w11,w2],[1,4,2,16,41,9,8,15,11,7,50,54,0]),([w24,w8,w1,w2],[12,1,9,3,2,6,8,41,5,42,77,0]),([w24,w0,w8,w1,w2],[3,9,8,2,6,1,7,5,42,0]),([w0,w3,w28,w11,w2],[1,6,15,9,4,13,11,7,37,39,38,0]),([w24,w8,w3,w1,w2],[12,1,9,10,2,5,27,6,77]),([w5,w0,w16,w2],[1,12,3,2,11,7,43,40,49,0]),([w5,w50,w0,w3],[5,6,2,8,3,1,10,13,38,0]),([w27,w43,w0,w1,w2],[1,2,3,7,36,11,6,4,9,5,0])]
noncomputable def s5_G4x24:=[([w22,w0,w3,w1,w2],[2,1,9,10,7,5,4,11,6,13,37,40]),([w23,w0,w3,w1,w2],[2,3,9,5,7,8,1,10,37,40]),([w157,w56,w0,w1,w2],[1,4,3,9,8,5,41,0]),([w19,w56,w0,w1,w2],[1,4,3,9,8,7,5,40,37,0]),([w5,w19,w9,w0,w2],[4,2,3,9,14,11,17,5,8,7,1,56,39,0]),([w27,w5,w9,w0,w2],[4,7,2,8,9,5,1,3,41,43,0]),([w5,w0,w3,w1,w37],[1,2,7,5,3,8,16,46,10,36,39,0]),([w4,w5,w0,w3,w20],[6,9,2,8,1,7,57,39,38]),([w4,w7,w33,w2],[12,10,5,6,2,1,48,47,44,38,0]),([w4,w5,w23,w3,w2],[3,4,2,13,7,9,5,1,14,36,42,0]),([w6,w0,w3,w112,w2],[9,2,3,1,5,4,61,15,19,8,45,38]),([w158,w0,w3,w1,w2],[11,3,1,14,13,45,4,6,9,5,40]),([w13,w6,w0,w1,w2],[3,2,11,1,36,9,5,4,6,21,49,0]),([w79,w0,w3,w1,w2],[9,2,10,1,12,4,6,5,40,38,45]),([w6,w8,w71,w1,w2],[11,3,1,12,9,4,6,2,19,37,39,0]),([w32,w6,w8,w1,w2],[9,3,12,1,39,11,6,5,37,36]),([w181,w0,w3,w1,w2],[2,3,9,5,14,8,1,10,55,40]),([w46,w0,w3,w1,w2],[3,2,9,5,4,55,1,18,77,36]),([w7,w60,w3,w1,w2],[12,1,6,10,84,2,39,0]),([w22,w24,w3,w1,w2],[2,9,10,8,5,6,1,7,36,0]),([w13,w23,w0,w1,w2],[3,7,4,2,8,9,5,1,11,6,56,55,0])]
noncomputable def s5_G4x25:=[([w7,w9,w6,w3,w2],[4,5,12,11,13,60,3,2,6]),([w5,w9,w6,w3],[7,12,2,5,1,13,8,46,11,60,36,39,0]),([w7,w9,w6,w0,w2],[2,8,5,11,10,3,1,4,6,19,48,0]),([w12,w5,w9,w0,w3],[2,3,5,14,8,6,7,11,10,46,36,42,0]),([w9,w0,w3,w10,w2],[3,11,4,12,5,2,56,1,9,0]),([w48,w0,w8,w14,w2],[1,7,8,2,3,17,6,4,5,9,54,44,0]),([w22,w0,w8,w1,w2],[1,8,9,3,2,4,11,6,7,5,42]),([w4,w7,w0,w2,w54],[10,1,11,8,2,5,4,27,47,6,0]),([w4,w0,w3,w10,w2],[3,11,1,9,5,13,44,4,36,0]),([w4,w13,w5,w0,w2],[3,1,2,8,7,49,4,9,6,0]),([w32,w6,w3,w1,w2],[9,1,2,11,5,12,36,3,6,45]),([w24,w6,w3,w1,w2],[1,2,3,8,5,39,6,10,16,38,0]),([w166,w6,w0,w1,w2],[2,3,11,1,5,4,6,9,19,45,40,36]),([w88,w0,w3,w21,w2],[2,13,9,15,5,8,11,7,61,38,0]),([w0,w1,w21,w18,w2],[1,7,5,2,8,46,3,11,0]),([w0,w3,w28,w21,w2],[1,2,15,5,8,11,9,7,39,38,61,0]),([w75,w6,w0,w1,w2],[8,3,11,2,5,1,4,6,19,45,46]),([w12,w7,w5,w0,w1],[2,4,7,5,10,6,1,8,3,18,11,38,55,0]),([w25,w0,w1,w18,w2],[7,5,2,8,9,1,3,11,61,46,0]),([w5,w0,w1,w17],[1,12,7,2,6,3,50,41,40,0]),([w7,w60,w1,w2],[12,1,6,2,10,49,48,3,57,84,0]),([w5,w48,w0,w8,w2],[1,4,8,3,11,9,6,50,2,37,43]),([w23,w0,w8,w1,w2],[9,3,2,7,8,1,6,4,5,37,81,39,0]),([w22,w13,w0,w1,w2],[1,8,2,3,7,4,11,6,9,5,0]),([w27,w0,w39,w1,w2],[4,3,7,2,11,6,1,23,19,9,50,36,43,0]),([w100,w23,w0,w1,w2],[9,3,7,5,2,8,1,40])]
noncomputable def s5_G4x26:=[([w165,w56,w0,w1,w2],[1,9,3,4,8,2,6,43]),([w22,w5,w9,w3,w2],[2,13,8,7,23,9,5,1,14,57,42,0]),([w0,w8,w1,w37],[1,2,3,7,53,11,17,52,16,63,40,0]),([w0,w8,w3,w1,w37],[1,3,6,5,13,10,17,2,16,40,7,36,39]),([w44,w0,w3,w1,w37],[1,10,13,3,6,14,17,7,40,53,39]),([w23,w3,w1,w14,w2],[2,7,5,1,3,8,13,10,9,46]),([w4,w5,w19,w0,w2],[3,1,8,9,2,14,4,23,5,7,42,44]),([w179,w0,w1,w2],[1,4,3,11,66,43,37]),([w0,w34,w8,w1,w2],[4,3,1,2,11,6,43,36,37,0]),([w0,w1,w36,w18,w2],[1,6,7,2,57,48,18,3]),([w15,w0,w3,w1,w10],[3,6,5,1,13,10,4,37,16,18,2,7,39,0]),([w13,w5,w0,w1,w2],[1,4,8,2,11,6,3,7,50,43,41]),([w7,w0,w68,w1],[1,12,7,8,10,11,45,48,2,3,38,64,0]),([w0,w1,w10,w113,w2],[3,5,4,11,51,1,2,6,43,0]),([w5,w0,w1,w10],[1,4,7,2,5,3,49,51,43,37,0]),([w5,w0,w11,w2],[1,4,3,2,9,7,41,54,37,50,0]),([w0,w28,w16,w2],[1,12,2,3,5,11,43,9,7,49,85,0]),([w24,w19,w0,w1,w2],[3,9,8,2,5,1,6,42,62,0]),([w19,w23,w0,w1,w2],[3,9,2,5,14,8,7,1,40,0]),([w26,w13,w5,w0],[1,12,3,2,8,6,41,5,76,0]),([w22,w39,w3,w1,w2],[2,1,3,7,8,19,11,6,13,9,5,10,0]),([w27,w22,w0,w1,w2],[1,8,2,9,3,4,7,5,61,62,0]),([w13,w0,w39,w1,w2],[4,3,6,2,1,7,54,49,41,51,0]),([w43,w13,w0,w1,w2],[1,2,3,6,54,4,17,18,7,51,0]),([w27,w23,w0,w1,w2],[9,3,5,7,2,8,1,0])]
noncomputable def s5_G4x27:=[([w7,w9,w0,w10,w2],[4,12,5,11,10,3,2,56,1,0]),([w3,w1,w53,w2],[2,10,5,63,8,3,46,37,40,36,0]),([w5,w0,w3,w1,w20],[1,2,7,6,3,8,57,18,15,10,62]),([w4,w5,w6,w0,w3],[2,5,8,3,36,39,46,42,0]),([w170,w0,w3,w1,w2],[2,13,4,3,6,10,26,7,36,37,40]),([w5,w0,w3,w21,w2],[1,2,3,11,7,8,63,17,15,14,61]),([w22,w55,w0,w3,w2],[2,9,10,8,5,4,6,1,19,0]),([w6,w0,w1,w17],[3,2,9,6,1,36,74,52,50,45,0]),([w7,w31,w0,w3,w2],[1,12,6,14,37,40,2,39,0]),([w12,w0,w1,w17],[3,9,4,2,12,6,50,1,7,36,59,81,55,0]),([w0,w3,w211,w1,w2],[1,9,10,2,6,13,18,5,36,37,62]),([w102,w0,w3,w1,w2],[9,10,1,12,2,5,6,14,37,36]),([w13,w5,w0,w11,w2],[1,12,3,41,9,11,4,7,0]),([w13,w5,w0,w1,w10],[1,12,7,41,5,11,4,0])]
noncomputable def s5_G4x28:=[([w153,w0,w3,w1,w2],[1,8,4,3,7,5,11,6,13,10,40,37]),([w169,w0,w3,w1,w2],[1,8,4,3,7,5,2,10,37,40,39]),([w0,w197,w1,w2],[1,4,9,3,2,5,11,40,37,51,43]),([w56,w0,w8,w1,w2],[1,3,9,4,8,6,2,14,37,40]),([w13,w0,w1,w14,w2],[6,1,2,3,54,5,17,4,7,44,49,0]),([w32,w8,w1,w14,w2],[3,6,2,1,12,17,4,53,5,9,7,0]),([w4,w19,w0,w1,w58],[2,8,9,1,14,5,4,11,7,20,62,0]),([w19,w0,w1,w20],[1,2,9,5,8,3,14,62,65,42,0]),([w4,w5,w39,w3,w2],[2,3,4,1,7,9,23,6,13,14,42,0]),([w78,w0,w34,w1,w2],[1,3,4,11,2,6,43,36,0]),([w6,w3,w1,w53,w2],[2,3,11,8,5,36,0]),([w7,w0,w1,w63,w2],[4,6,5,12,10,7,87,36,38,0]),([w13,w15,w0,w1,w2],[3,2,1,6,51,9,4,18,7,41,45,0]),([w15,w0,w1,w10],[2,7,3,5,1,51,11,4,16,37,65,0]),([w32,w15,w8,w1,w2],[9,3,1,2,4,12,39,45,36,86]),([w0,w1,w17,w95,w2],[9,3,6,12,1,2,7,74,36,41,0]),([w5,w0,w3,w1,w10],[1,7,4,5,10,13,3,39,15,37]),([w0,w8,w1,w110,w2],[1,12,2,7,3,5,9,6,36,37,71,39,0]),([w5,w0,w3,w11,w2],[1,3,4,9,7,13,14,39,15,37]),([w24,w19,w1,w2],[4,1,9,3,2,5,8,43,6,42,77,0]),([w5,w132,w0,w1,w2],[2,1,4,3,7,11,6,8,10,14,37,40,0])]
noncomputable def s5_G4x29:=[([w119,w0,w3,w1,w2],[4,13,2,3,7,9,6,10,14,40,37,0]),([w133,w0,w3,w1,w2],[1,8,4,3,7,10,14,2,40,36,0]),([w13,w5,w9,w0,w2],[4,7,9,2,8,11,17,6,1,3,43,41,0]),([w32,w3,w1,w14,w2],[2,6,5,3,1,4,10,12,9,7,36,38,37]),([w22,w19,w0,w1,w2],[1,8,3,2,9,4,11,7,14,5,62,0]),([w4,w0,w8,w28,w2],[2,1,8,6,9,4,11,3,5,7,42,53,44]),([w5,w55,w6,w0,w3],[2,5,11,8,3,16,7,1,10,4,39]),([w6,w0,w80,w1],[2,10,8,16,14,6,1,11,13,39,52,45,0]),([w31,w0,w1,w18,w2],[4,1,6,7,48,3,40]),([w0,w3,w28,w36,w2],[1,2,6,16,8,9,11,7,36,38,39,0]),([w32,w15,w3,w1,w2],[9,10,2,1,6,86,4,5,37]),([w24,w15,w3,w1,w2],[8,9,10,2,6,4,1,5,39,0]),([w75,w15,w0,w1,w2],[2,3,6,1,51,4,5,18,15,57,0]),([w15,w23,w3,w1,w2],[8,3,9,13,2,7,5,1,10,14,42]),([w5,w0,w8,w11,w2],[1,4,9,3,12,37,6,14,39,38]),([w0,w3,w1,w110,w2],[1,12,2,6,5,3,10,9,7,40,37]),([w43,w23,w3,w1,w2],[8,13,3,17,2,7,9,5,1,14,36,0]),([w5,w100,w0,w1,w2],[2,1,4,3,7,9,6,13,50,37,43,0])]
noncomputable def s5_G4x30:=[([w12,w4,w1,w18,w2],[1,5,2,4,38,6,3,18,16,36,47,0]),([w4,w7,w69,w2],[5,6,22,8,12,10,1,48,4,2,44,47,0]),([w7,w33,w6,w1,w2],[12,5,1,11,2,10,9,45,21,6,36,46]),([w7,w137,w0,w1,w2],[5,8,11,2,10,1,9,27,4,6,21,37,0]),([w4,w7,w0,w20,w2],[2,8,6,1,11,10,5,57,48,38,0]),([w4,w42,w3,w2,w35],[2,6,14,13,1,8,3,5,57,48]),([w4,w7,w3,w2,w35],[4,6,12,1,14,9,13,2,5,0]),([w12,w4,w7,w2],[4,2,10,1,5,47,12,22,6,36,38,68,0]),([w31,w0,w42,w3,w2],[4,13,6,14,3,37,40,48]),([w25,w1,w18,w2],[1,4,7,9,2,46,8,78,11,50,0]),([w33,w0,w1,w10,w2],[10,2,5,12,11,3,48,37,43,49,0])]
noncomputable def s5_G4x31:=[([w22,w7,w0,w1,w2],[1,8,7,5,2,4,11,6,3,46]),([w4,w7,w0,w10,w2],[11,1,10,5,4,22,2,44,71,48,0]),([w85,w3,w1,w2,w35],[2,9,10,4,14,6,13,8,1,5,37,38]),([w47,w0,w3,w1,w2],[4,3,5,12,55,40,32,18,15,38]),([w46,w7,w0,w1,w2],[5,10,2,11,4,1,3,55,18,49,0])]
noncomputable def s5_G4x32:=[([w4,w7,w5,w0,w2],[2,10,1,7,8,11,9,48,38,49,44,0]),([w4,w0,w1,w11,w2],[7,6,2,1,4,9,23,36,54,44,0]),([w25,w3,w1,w21,w2],[7,5,2,8,11,1,17,9,36,0]),([w0,w138,w3,w1,w2],[1,12,8,10,11,37,90,27,36]),([w74,w31,w0,w3,w2],[1,12,6,10,83,2,7,39,0]),([w115,w31,w0,w1,w2],[1,4,7,6,3,48]),([w49,w0,w1,w11,w2],[6,7,9,4,1,2,37,41,36,56,0]),([w73,w0,w1,w11,w2],[7,6,1,12,4,2,36,44,0])]
noncomputable def s5_G4x33:=[([w7,w15,w9,w3,w2],[6,4,12,14,1,13,9,3,2,5,0]),([w7,w9,w0,w2,w54],[4,5,11,10,2,8,27,1,6,43,48,0]),([w125,w0,w3,w1,w2],[3,1,6,5,9,2,13,10,37,36]),([w4,w7,w6,w0,w2],[2,8,10,11,5,6,21,1,46,47,0]),([w30,w0,w8,w11,w2],[6,4,12,9,7,1,56,15,38,0]),([w30,w104,w3,w1,w2],[2,6,10,3,5,13,8,1,9,7,37,39]),([w89,w0,w1,w16,w2],[5,7,11,12,1,69,2,36,0]),([w120,w0,w1,w16,w2],[5,7,4,1,12,2,9,73,49,0]),([w125,w0,w8,w1,w2],[1,12,3,9,5,40,39,36]),([w30,w0,w3,w11,w2],[15,4,12,6,9,10,1,56,38,0]),([w0,w1,w63,w2],[4,5,7,10,48,49,12,87,0]),([w0,w3,w1,w63,w2],[4,10,5,6,12,87,16,37,0])]
noncomputable def s5_G4x34:=[([w0,w14,w11,w2],[2,3,6,1,9,54,15,4,16,72,37,0]),([w0,w3,w14,w11,w2],[15,10,1,9,6,13,4,17,37,16,38,0]),([w4,w0,w1,w16,w2],[5,7,2,1,4,11,36,9,43,49,0]),([w0,w62,w1,w2],[4,9,3,53,41,12,88,0]),([w0,w3,w62,w1,w2],[4,3,6,12,9,10,88,37,0]),([w7,w15,w33,w1,w2],[6,10,2,12,1,9,4,5,48,18,7,0])]
noncomputable def s5_G4x35:=[([w0,w8,w14,w11,w2],[1,9,3,7,4,17,37,15,6,54,38,0]),([w30,w6,w8,w1,w2],[2,3,11,1,63,9,6,5,36,0]),([w0,w8,w62,w1,w2],[4,3,9,12,6,88,36,39,0]),([w6,w0,w1,w18,w29],[2,1,16,8,5,4,15,6,11,3,46,64,0]),([w7,w0,w1,w57,w2],[1,7,5,4,8,2,3,11,40,37]),([w0,w42,w3,w36,w2],[1,6,14,13,10,18,3,40,38,48]),([w7,w0,w36,w2],[1,2,6,10,48,7,16,38,18,40,57,47,0])]
noncomputable def s5_G4x36:=[([w66,w0,w3,w28,w1],[1,2,4,14,3,8,37,16,13,10,9,39,38,0]),([w26,w5,w38,w0,w3],[3,6,10,5,4,15,1,2,13,8,24,0]),([w26,w5,w45,w0,w3],[3,6,5,4,8,15,1,10,13,2,25,38,0]),([w0,w3,w1,w20,w2],[1,9,10,2,6,13,18,5,62,36,38,37]),([w12,w8,w1,w14],[11,2,3,4,12,6,1,66,9,53,63,42,0]),([w24,w3,w1,w20,w2],[9,10,2,8,6,1,18,5,36,0]),([w178,w6,w0,w3,w2],[11,8,3,2,9,5,4,6,19,1,45]),([w5,w6,w0,w3,w21],[5,11,2,8,1,3,63,38,39]),([w6,w0,w1,w10,w2],[3,11,2,1,4,36,19,5,51,45,0]),([w5,w23,w6,w3,w1],[4,2,7,13,3,5,16,1,8,10,36,46,0]),([w0,w1,w10,w35],[3,4,2,7,51,11,5,12,1,0]),([w0,w3,w1,w10,w35],[3,4,12,6,5,10,1,2,7,55,39,0]),([w7,w0,w3,w36,w2],[1,6,10,9,14,13,2,16,18,40,36,38]),([w0,w3,w212,w1,w2],[1,9,10,6,13,14,2,18,37,40]),([w7,w102,w0,w1,w2],[12,1,2,10,6,3,5,7,37,36,38,70,0]),([w79,w0,w1,w10,w2],[3,11,12,1,4,2,36,45,0]),([w46,w0,w1,w10,w2],[11,3,5,4,1,2,51,37,55,0])]
noncomputable def s5_G4x37:=[([w12,w66,w0,w3,w1],[9,10,2,5,4,6,1,14,8,86,37]),([w5,w0,w3,w93,w2],[1,8,4,3,9,7,6,13,2,14,37,39]),([w12,w56,w0,w3,w1],[2,3,9,5,8,6,1,14,7,4,10,36,55]),([w5,w9,w6,w3,w2],[2,1,9,8,39,11,5,13,7,36,0]),([w12,w8,w3,w1,w14],[3,4,12,1,13,10,14,6,2,5,9,0]),([w0,w3,w1,w228,w2],[1,3,6,5,13,10,2,17,16,40,37]),([w4,w25,w3,w1,w2],[1,2,5,7,8,9,36,11,39,0]),([w0,w8,w1,w20,w2],[1,9,3,8,2,42,7,62]),([w78,w0,w34,w3,w1],[1,12,3,7,10,2,27,6,82,38,0]),([w161,w0,w34,w3,w1],[1,3,13,10,4,7,2,26,6,40,41]),([w0,w34,w8,w1],[1,12,6,2,3,41,11,53,40,43,0]),([w44,w0,w34,w3,w1],[1,3,13,10,6,4,5,40,41,39]),([w13,w5,w6,w0,w1],[7,1,2,8,3,5,41,11,4,0]),([w12,w77,w0,w3,w1],[8,3,5,4,14,6,1,55,2,38,36,39,0]),([w0,w1,w94,w2],[4,9,3,2,5,6,12,50,40,37,0]),([w12,w22,w5,w3,w1],[2,1,3,8,19,13,5,10,42,63,38,0]),([w7,w15,w0,w1,w10],[5,1,10,7,37,3,4,18,6,51,39,0]),([w5,w0,w1,w17,w2],[1,4,8,3,50,6,2,7,37]),([w0,w8,w108,w2],[4,9,3,2,53,41,12,5,56,43,0]),([w5,w41,w0,w3],[1,2,16,3,4,10,13,15,8,38,0]),([w26,w13,w5,w0,w3],[4,1,12,10,3,5,2,27,6,76,0]),([w26,w5,w0,w92,w3],[4,13,3,10,5,6,2,26,41,0])]
noncomputable def s5_G4x38:=[([w66,w6,w0,w3,w1],[5,2,3,11,1,14,8,4,13,9,39,37]),([w56,w6,w0,w3,w1],[5,2,9,8,10,7,36,4,45,38]),([w7,w9,w6,w2],[2,11,1,4,5,8,12,46,3,6,60,48,0]),([w7,w0,w67,w2],[4,5,6,12,3,10,11,56,38,40,0]),([w9,w0,w10,w2],[11,3,12,2,5,4,43,51,1,6,56,0]),([w0,w1,w14,w17,w2],[2,6,1,3,54,9,5,41,50,0]),([w19,w0,w1,w37,w2],[1,11,3,2,53,17,19,5,14,80,39]),([w4,w0,w10,w2],[3,11,1,2,8,5,4,6,43,47,51,44,0]),([w30,w0,w11,w2],[6,2,3,4,54,9,15,1,12,0]),([w77,w6,w0,w3,w1],[5,8,3,2,14,1,45,4,46,36,39]),([w5,w6,w0,w3,w1],[2,5,3,8,7,1,46,10,39,36,45]),([w15,w0,w1,w17,w2],[3,9,2,1,4,36,6,18,7,59]),([w130,w0,w3,w1,w2],[6,1,9,10,5,13,37,36]),([w0,w1,w10,w2],[4,1,3,11,2,5,43,51,37,0]),([w19,w1,w64,w2],[3,4,1,11,2,66,43,6,41,80]),([w26,w5,w23,w0,w3],[2,3,4,5,16,10,6,17,1,8,38,76,0])]
noncomputable def s5_G4x39:=[([w12,w7,w9,w0,w2],[2,10,11,5,4,6,3,18,56,46,36,47,0]),([w5,w9,w0,w8,w2],[4,8,3,9,7,11,17,6,1,2,14,56,39,0]),([w0,w1,w10,w14,w2],[2,5,1,3,51,11,17,4,6,0]),([w78,w0,w34,w1],[1,12,3,2,6,7,53,11,82,41,0]),([w0,w34,w8,w3,w1],[4,3,6,12,1,10,40,2,39,38,0]),([w5,w6,w0,w8,w1],[2,7,1,3,8,41,5,39,53,45,0]),([w12,w13,w5,w0,w1],[4,3,6,1,7,5,2,8,18,11,41,50,0]),([w7,w5,w0,w1,w10],[1,12,7,5,37,3,11,4,38,39]),([w26,w22,w5,w0,w3],[2,1,8,3,5,16,10,6,4,19,42,0])]
noncomputable def s5_G4x40:=[([w0,w3,w1,w225,w2],[1,2,3,4,6,13,12,10,5,9,16,7,80,37]),([w0,w3,w1,w226,w2],[1,2,3,6,10,4,24,5,15,7,36,40,37]),([w0,w3,w1,w223,w2],[1,8,3,6,5,25,4,38,10,15,37,40]),([w12,w5,w3,w1,w14],[2,1,5,3,8,6,13,11,10,46,36,42,0]),([w7,w33,w1,w14,w2],[6,5,2,1,7,4,89,38,44,36]),([w12,w4,w5,w0,w3],[2,3,5,8,14,6,1,7,4,36,39,0]),([w4,w75,w0,w2],[2,5,6,8,3,11,1,13,38,47,44,0]),([w103,w0,w1,w2],[12,3,5,11,66,43,4,20,37,0]),([w13,w6,w0,w1],[2,3,6,1,7,45,11,36,16,4,49,52,0]),([w6,w8,w71,w1],[3,19,12,7,9,1,53,11,21,4,2,45,52,0]),([w32,w6,w8,w1],[12,7,9,11,1,2,53,52,39,45,0]),([w6,w0,w8,w28,w1],[2,6,1,3,8,7,16,39,53,52,59,45,0]),([w0,w201,w3,w1,w2],[4,13,2,3,5,14,10,40,55,39]),([w47,w0,w1,w2],[2,4,11,5,3,12,49,37,22,18,40,55,51,0]),([w0,w8,w70,w1],[4,9,11,12,14,6,7,55,39,40,0]),([w12,w32,w0,w8,w1],[3,9,4,2,12,45,36,55,0]),([w12,w43,w5,w3,w1],[8,1,2,3,6,13,5,18,11,10,57,42,0]),([w128,w0,w1,w17,w2],[3,9,1,4,12,2,7,59,36,0]),([w13,w0,w1,w17,w2],[1,12,3,9,11,6,7,71,37,0]),([w127,w0,w1,w10,w2],[3,12,11,1,4,2,6,71,43,36,0]),([w65,w0,w8,w2],[1,12,9,3,8,7,6,53,14,44,66,0]),([w26,w5,w0,w39,w3],[2,3,4,6,15,10,19,5,1,8,38,76,0])]
noncomputable def s5_G4x41:=[([w0,w3,w28,w93,w2],[1,8,3,4,9,6,5,13,2,11,7,36,37]),([w0,w3,w1,w222,w2],[1,8,3,4,6,13,38,10,15,5,36,37,62]),([w12,w7,w1,w14,w2],[2,5,1,11,10,6,3,18,36,47,46,0]),([w19,w0,w1,w20,w2],[1,3,9,8,2,42,6,5,0]),([w4,w13,w0,w2],[2,7,3,1,6,44,11,36,4,5,41,47,0]),([w19,w30,w6,w1,w2],[2,11,3,1,63,9,14,36,52,0]),([w88,w6,w0,w8,w1],[2,8,3,9,7,11,4,6,59,45,0]),([w0,w3,w214,w1,w2],[1,14,10,2,5,13,11,28,34,46,37,40]),([w32,w6,w0,w8,w1],[9,3,7,2,53,1,12,6,40]),([w6,w0,w8,w1],[2,3,9,6,1,7,45,11,36,39,52,0]),([w155,w0,w1,w57,w2],[1,7,5,4,8,2,11,50]),([w12,w13,w0,w1],[3,4,7,6,2,55,49,1,16,36,45,50,0]),([w15,w0,w1,w10,w2],[3,2,1,49,36,5,6,43,0]),([w136,w0,w1,w17,w2],[3,9,4,1,12,2,5,75,41,0]),([w83,w0,w1,w17,w2],[9,3,6,12,1,74,2,36,0]),([w96,w7,w0,w1],[5,7,4,10,2,12,49,48,3,64,55,0]),([w8,w1,w64,w2],[3,12,1,2,7,11,41,53,5,80,0]),([w8,w3,w1,w64,w2],[3,12,1,10,6,2,5,30,7,38,80,0])]
noncomputable def s5_G4x42:=[([w5,w0,w106,w3,w1],[1,8,4,7,5,3,16,13,10,37,39,38]),([w5,w9,w6,w0,w3],[2,5,8,3,36,11,1,10,4,39,0]),([w9,w0,w3,w57,w2],[2,5,7,4,9,1,3,10,11,8,36,56]),([w0,w8,w1,w37,w2],[1,3,2,63,53,17,5,0]),([w4,w0,w3,w57,w2],[2,9,7,8,5,3,4,36,39,44]),([w27,w4,w5,w0,w2],[3,1,2,8,9,7,4,23,5,50,44,0]),([w124,w0,w34,w1],[1,4,11,3,2,5,14,66,41,82,43]),([w19,w0,w34,w1],[1,4,2,11,14,3,66,43,37,41]),([w185,w6,w0,w1,w2],[8,10,2,11,1,5,3,4,6,19,45,46]),([w7,w6,w0,w1,w2],[8,11,2,10,5,1,3,4,6,19,45,46]),([w7,w79,w0,w1,w2],[1,12,5,11,10,8,3,2,4,6,45]),([w6,w0,w8,w143,w1],[3,9,45,11,12,2,40,36,39,0]),([w6,w0,w194,w3,w1],[2,3,8,9,11,39]),([w0,w1,w57,w233,w2],[4,1,7,5,9,49,0]),([w19,w15,w0,w28,w1],[8,3,14,2,5,1,16,39,51,62,65,0]),([w7,w0,w68,w1,w2],[1,12,8,11,10,2,3,6,45,0]),([w5,w0,w1,w10,w2],[1,4,3,49,5,7,40]),([w7,w23,w0,w1,w2],[7,5,2,10,8,3,1,11,4,37,79,38,0])]
noncomputable def s5_G4x43:=[([w0,w80,w1,w14,w2],[2,6,1,10,54,17,4,63,5,9,0]),([w4,w7,w33,w0,w2],[6,5,10,2,48,1,69]),([w22,w6,w0,w8,w1],[2,8,3,9,6,11,7,42,0]),([w6,w0,w1,w17,w2],[3,9,2,1,4,36,6,5,50,41,0]),([w5,w19,w6,w0,w1],[2,5,3,8,14,1,19,43,39,45,0]),([w5,w6,w39,w3,w1],[2,7,4,1,3,5,19,11,8,13,10,46,0]),([w27,w5,w6,w0,w1],[7,1,2,8,5,3,19,16,4,43,45,0]),([w7,w31,w0,w2],[1,12,2,6,49,48,7,40,64,0]),([w5,w84,w0,w3,w1],[4,2,7,3,6,19,39,14,8,10,38,0]),([w12,w27,w5,w0,w1],[4,3,1,7,2,8,5,16,49,43,0]),([w26,w43,w5,w0,w3],[8,1,2,3,6,15,10,5,4,17,57,0])]
noncomputable def s5_D4:=(BN (BN (BN (BN (BN (BN (BL s5_G4x0) (BL s5_G4x1)) (BL s5_G4x2)) (BN (BL s5_G4x3) (BN (BL s5_G4x4) (BL s5_G4x5)))) (BN (BN (BN (BL s5_G4x6) (BL s5_G4x7)) (BL s5_G4x8)) (BN (BL s5_G4x9) (BL s5_G4x10)))) (BN (BN (BN (BL s5_G4x11) (BN (BL s5_G4x12) (BL s5_G4x13))) (BL s5_G4x14)) (BN (BN (BL s5_G4x15) (BL s5_G4x16)) (BN (BL s5_G4x17) (BL s5_G4x18))))) (BN (BN (BN (BN (BL s5_G4x19) (BL s5_G4x20)) (BL s5_G4x21)) (BN (BN (BN (BL s5_G4x22) (BL s5_G4x23)) (BN (BL s5_G4x24) (BL s5_G4x25))) (BN (BN (BL s5_G4x26) (BL s5_G4x27)) (BN (BL s5_G4x28) (BL s5_G4x29))))) (BN (BN (BN (BL s5_G4x30) (BN (BL s5_G4x31) (BL s5_G4x32))) (BN (BL s5_G4x33) (BN (BL s5_G4x34) (BL s5_G4x35)))) (BN (BN (BN (BL s5_G4x36) (BL s5_G4x37)) (BN (BL s5_G4x38) (BL s5_G4x39))) (BN (BN (BL s5_G4x40) (BL s5_G4x41)) (BN (BL s5_G4x42) (BL s5_G4x43)))))))
set_option maxHeartbeats 0 in theorem s5_C4x0 : K true s5_T s5_t 3 s5_D3 s5_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x1 : K true s5_T s5_t 3 s5_D3 s5_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x2 : K true s5_T s5_t 3 s5_D3 s5_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x3 : K true s5_T s5_t 3 s5_D3 s5_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x4 : K true s5_T s5_t 3 s5_D3 s5_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x5 : K true s5_T s5_t 3 s5_D3 s5_G4x5 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x6 : K true s5_T s5_t 3 s5_D3 s5_G4x6 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x7 : K true s5_T s5_t 3 s5_D3 s5_G4x7 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x8 : K true s5_T s5_t 3 s5_D3 s5_G4x8 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x9 : K true s5_T s5_t 3 s5_D3 s5_G4x9 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x10 : K true s5_T s5_t 3 s5_D3 s5_G4x10 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x11 : K true s5_T s5_t 3 s5_D3 s5_G4x11 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x12 : K true s5_T s5_t 3 s5_D3 s5_G4x12 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x13 : K true s5_T s5_t 3 s5_D3 s5_G4x13 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x14 : K true s5_T s5_t 3 s5_D3 s5_G4x14 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x15 : K true s5_T s5_t 3 s5_D3 s5_G4x15 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x16 : K true s5_T s5_t 3 s5_D3 s5_G4x16 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x17 : K true s5_T s5_t 3 s5_D3 s5_G4x17 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x18 : K true s5_T s5_t 3 s5_D3 s5_G4x18 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x19 : K true s5_T s5_t 3 s5_D3 s5_G4x19 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x20 : K true s5_T s5_t 3 s5_D3 s5_G4x20 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x21 : K true s5_T s5_t 3 s5_D3 s5_G4x21 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x22 : K true s5_T s5_t 3 s5_D3 s5_G4x22 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x23 : K true s5_T s5_t 3 s5_D3 s5_G4x23 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x24 : K true s5_T s5_t 3 s5_D3 s5_G4x24 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x25 : K true s5_T s5_t 3 s5_D3 s5_G4x25 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x26 : K true s5_T s5_t 3 s5_D3 s5_G4x26 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x27 : K true s5_T s5_t 3 s5_D3 s5_G4x27 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x28 : K true s5_T s5_t 3 s5_D3 s5_G4x28 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x29 : K true s5_T s5_t 3 s5_D3 s5_G4x29 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x30 : K true s5_T s5_t 3 s5_D3 s5_G4x30 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x31 : K true s5_T s5_t 3 s5_D3 s5_G4x31 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x32 : K true s5_T s5_t 3 s5_D3 s5_G4x32 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x33 : K true s5_T s5_t 3 s5_D3 s5_G4x33 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x34 : K true s5_T s5_t 3 s5_D3 s5_G4x34 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x35 : K true s5_T s5_t 3 s5_D3 s5_G4x35 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x36 : K true s5_T s5_t 3 s5_D3 s5_G4x36 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x37 : K true s5_T s5_t 3 s5_D3 s5_G4x37 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x38 : K true s5_T s5_t 3 s5_D3 s5_G4x38 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x39 : K true s5_T s5_t 3 s5_D3 s5_G4x39 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x40 : K true s5_T s5_t 3 s5_D3 s5_G4x40 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x41 : K true s5_T s5_t 3 s5_D3 s5_G4x41 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x42 : K true s5_T s5_t 3 s5_D3 s5_G4x42 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x43 : K true s5_T s5_t 3 s5_D3 s5_G4x43 = true := rfl
theorem s5_I4 : LevelNT true s5_T 4 s5_D4 := (LN (LN (LN (LN (LN (LN (LL s5_B s5_W s5_I3 s5_C4x0) (LL s5_B s5_W s5_I3 s5_C4x1)) (LL s5_B s5_W s5_I3 s5_C4x2)) (LN (LL s5_B s5_W s5_I3 s5_C4x3) (LN (LL s5_B s5_W s5_I3 s5_C4x4) (LL s5_B s5_W s5_I3 s5_C4x5)))) (LN (LN (LN (LL s5_B s5_W s5_I3 s5_C4x6) (LL s5_B s5_W s5_I3 s5_C4x7)) (LL s5_B s5_W s5_I3 s5_C4x8)) (LN (LL s5_B s5_W s5_I3 s5_C4x9) (LL s5_B s5_W s5_I3 s5_C4x10)))) (LN (LN (LN (LL s5_B s5_W s5_I3 s5_C4x11) (LN (LL s5_B s5_W s5_I3 s5_C4x12) (LL s5_B s5_W s5_I3 s5_C4x13))) (LL s5_B s5_W s5_I3 s5_C4x14)) (LN (LN (LL s5_B s5_W s5_I3 s5_C4x15) (LL s5_B s5_W s5_I3 s5_C4x16)) (LN (LL s5_B s5_W s5_I3 s5_C4x17) (LL s5_B s5_W s5_I3 s5_C4x18))))) (LN (LN (LN (LN (LL s5_B s5_W s5_I3 s5_C4x19) (LL s5_B s5_W s5_I3 s5_C4x20)) (LL s5_B s5_W s5_I3 s5_C4x21)) (LN (LN (LN (LL s5_B s5_W s5_I3 s5_C4x22) (LL s5_B s5_W s5_I3 s5_C4x23)) (LN (LL s5_B s5_W s5_I3 s5_C4x24) (LL s5_B s5_W s5_I3 s5_C4x25))) (LN (LN (LL s5_B s5_W s5_I3 s5_C4x26) (LL s5_B s5_W s5_I3 s5_C4x27)) (LN (LL s5_B s5_W s5_I3 s5_C4x28) (LL s5_B s5_W s5_I3 s5_C4x29))))) (LN (LN (LN (LL s5_B s5_W s5_I3 s5_C4x30) (LN (LL s5_B s5_W s5_I3 s5_C4x31) (LL s5_B s5_W s5_I3 s5_C4x32))) (LN (LL s5_B s5_W s5_I3 s5_C4x33) (LN (LL s5_B s5_W s5_I3 s5_C4x34) (LL s5_B s5_W s5_I3 s5_C4x35)))) (LN (LN (LN (LL s5_B s5_W s5_I3 s5_C4x36) (LL s5_B s5_W s5_I3 s5_C4x37)) (LN (LL s5_B s5_W s5_I3 s5_C4x38) (LL s5_B s5_W s5_I3 s5_C4x39))) (LN (LN (LL s5_B s5_W s5_I3 s5_C4x40) (LL s5_B s5_W s5_I3 s5_C4x41)) (LN (LL s5_B s5_W s5_I3 s5_C4x42) (LL s5_B s5_W s5_I3 s5_C4x43)))))))
noncomputable def s5_G5x0:=[([w9,w0,w8,w1,w2],[41,7,4,9,12,2,53,1,17,5,37,69,39,56,0]),([w44,w9,w0,w3,w1,w2],[4,9,6,8,7,41,5,1,3,2,17,56,26,36,40,0]),([w4,w0,w8,w1,w2],[2,7,8,6,1,9,41,53,42,44,20,5,58,0]),([w44,w4,w0,w3,w1,w2],[1,9,7,2,13,6,44,5,4,3,20,26,38,40,42,0]),([w38,w9,w0,w3,w1,w2],[6,14,9,2,4,69,8,1,3,17,5,56,38,0]),([w4,w0,w3,w1,w2],[2,5,6,8,9,1,38,58,36,42,7,0]),([w50,w0,w3,w1,w2],[2,11,5,9,6,8,1,38,39,13,37,40,0])]
noncomputable def s5_G5x1:=[([w25,w0,w3,w1,w2],[2,9,5,7,11,8,39,78,46,37,0]),([w9,w6,w3,w1,w2],[46,2,1,9,8,5,13,4,12,39,36,17,0]),([w12,w9,w0,w3,w1,w2],[2,9,5,36,46,42,69,74,0]),([w0,w3,w1,w14,w2,w29],[2,1,7,11,8,38,63,14,9,3,36,73,0]),([w22,w4,w0,w3,w1,w2],[2,8,5,7,9,6,3,1,20,39,46,0]),([w12,w4,w0,w3,w1,w2],[2,9,5,8,36,39,1,4,38,58,0])]
noncomputable def s5_G5x2:=[([w38,w0,w3,w1,w2,w29],[9,7,2,1,14,4,13,8,37,24,11,15,3,6,38,39,36,40,0]),([w26,w38,w0,w3,w1,w2],[4,2,1,9,6,37,3,7,13,8,24,11,5,38,40,39,0]),([w45,w0,w3,w1,w2,w29],[9,7,11,1,8,13,2,39,25,4,14,15,3,6,37,36,40,0]),([w26,w45,w0,w3,w1,w2],[4,8,1,9,6,11,5,37,3,7,13,2,25,38,40,0]),([w31,w0,w3,w1,w2],[1,2,7,4,6,36,39,83,37,14,40,0]),([w0,w3,w1,w93,w2],[13,4,6,58,7,37,9,36,39,0]),([w4,w19,w0,w1,w2],[2,5,8,9,1,14,58,43,66,42,6,20,39,0]),([w4,w0,w3,w1,w20,w2],[2,8,6,9,1,3,20,5,36,38,57,39,0]),([w55,w6,w0,w3,w1,w2],[2,11,1,5,8,46,3,4,6,19,39,36,59,0])]
noncomputable def s5_G5x3:=[([w6,w0,w1,w18,w2],[3,2,8,9,5,1,59,50,64,46,19,10,38,0]),([w12,w0,w1,w18,w2],[50,3,4,5,74,9,1,6,2,18,10,64,59,38,49,0]),([w0,w1,w18,w2,w35],[64,6,7,4,50,12,81,9,19,1,10,5,38,48,0]),([w5,w0,w1,w18,w2],[1,4,2,7,38,67,9,3,8,10,64,50,37,0]),([w0,w1,w14,w18,w2],[5,64,2,1,38,6,3,73,9,10,15,50,0]),([w149,w4,w0,w3,w1,w2],[6,5,2,9,1,8,4,58,10,20,7,44,0]),([w4,w7,w0,w3,w1,w2],[5,6,1,58,7,38,37,10,36,0]),([w15,w0,w1,w18,w2],[64,9,2,7,6,1,3,75,4,5,18,10,57,59,50,48,0]),([w0,w3,w1,w81,w2],[13,4,8,6,67,39,3,37,36,0])]
noncomputable def s5_G5x4:=[([w4,w0,w203,w3,w1,w2],[5,6,9,1,8,58,4,10,20,2,44,7]),([w4,w3,w1,w2,w35],[2,42,7,8,6,1,9,4,12,14,13,36,5,38,0]),([w4,w7,w0,w1,w2],[5,6,2,1,38,48,7,40,9,36,49,37,58,0]),([w0,w3,w1,w72,w2],[13,4,5,7,73,37,3,39,79,0]),([w6,w0,w3,w1,w29],[2,16,11,1,8,5,7,39,14,13,46,6,3,36,45,0]),([w7,w0,w3,w1,w2,w29],[1,12,7,70,38,37,10,39,0])]
noncomputable def s5_G5x5:=[([w15,w9,w3,w1,w2],[2,57,14,9,36,13,6,1,12,4,5,46,39,0]),([w0,w3,w1,w36,w2],[1,2,6,14,9,8,36,57,13,18,42,37,40,0]),([w9,w0,w8,w3,w1,w2],[6,4,9,12,7,56,69,1,3,17,2,38,0]),([w19,w9,w0,w1,w2],[43,14,4,9,69,5,2,6,1,3,17,66,41,58,39,0]),([w4,w0,w8,w3,w1,w2],[7,1,9,6,44,58,4,3,20,2,36,0]),([w48,w0,w8,w1,w2],[4,1,6,7,9,37,41,8,2,5,53,39,40,43,0]),([w9,w6,w0,w3,w1,w2],[2,5,9,8,36,38,1,4,39,59,0]),([w4,w6,w0,w3,w1,w2],[2,8,5,9,36,38,39,46,42,0]),([w4,w38,w0,w3,w1,w2],[5,6,9,2,14,36,44,40,4,13,38,0]),([w0,w1,w16,w2],[4,5,7,1,2,11,12,49,40,43,36,37,0])]
noncomputable def s5_G5x6:=[([w0,w3,w1,w21,w2],[1,2,5,7,11,8,13,46,39,61,17,36,3,63,37,0]),([w7,w0,w1,w2,w29],[1,12,2,49,7,38,8,9,11,10,37,40,70,48,0]),([w25,w3,w1,w2],[2,9,1,5,7,11,39,8,78,46,0]),([w0,w1,w11,w2],[4,1,6,7,9,2,50,37,41,36,40,70,0]),([w0,w3,w1,w11,w2],[13,4,6,70,37,9,7,36,38,0]),([w12,w4,w3,w1,w2],[42,2,1,5,8,9,13,4,12,38,36,18,0]),([w4,w5,w0,w3,w1,w2],[2,7,1,8,38,36,3,9,14,39,58,0]),([w6,w0,w3,w1,w21,w2],[2,8,11,5,1,7,19,3,39,36,63,38,0]),([w0,w8,w1,w11,w2],[12,1,6,7,9,37,4,41,14,53,70,40,39,0])]
noncomputable def s5_G5x7:=[([w85,w0,w3,w1,w2],[8,10,9,5,6,2,13,38,37,39,58,0]),([w33,w0,w3,w1,w2],[10,9,5,7,69,37,12,39,36,0]),([w7,w0,w69,w1,w2],[5,7,48,12,37,10,11,2,3,8,38,40,79,49,0]),([w7,w0,w1,w10,w2],[12,1,10,11,5,37,4,49,3,71,48,38,40,0]),([w4,w7,w0,w2],[2,5,6,10,1,48,11,44,38,40,36,58,0]),([w0,w42,w3,w1,w2,w35],[4,6,14,8,10,48,2,19,1,3,28,5,37,40,38,0]),([w7,w0,w1,w2,w35],[49,4,6,48,12,7,3,19,1,5,81,37,38,0]),([w86,w0,w1,w2],[37,5,9,10,38,6,2,1,4,48,40,0])]
noncomputable def s5_G5x8:=[([w38,w0,w3,w28,w1,w2],[3,6,2,1,10,4,13,8,37,24,5,9,7,15,38,39,36,40,0]),([w45,w0,w3,w28,w1,w2],[3,6,5,1,8,13,2,37,25,4,10,9,7,15,38,36,40,0]),([w4,w5,w0,w3,w2],[2,3,1,9,7,8,14,36,38,10,13,39,44,42,0]),([w7,w0,w3,w1,w2,w35],[4,6,10,12,81,37,2,19,1,7,5,39,38,0]),([w0,w107,w1,w2],[37,9,5,3,7,39,2,4,1,53,40,0]),([w5,w15,w0,w3,w1,w2],[2,1,3,8,7,39,36,6,10,14,38,75,0]),([w0,w8,w71,w1,w2],[9,3,53,12,37,6,7,2,8,14,40,39,66,41,0]),([w32,w0,w3,w1,w2],[2,9,5,7,3,12,37,74,38,53,0]),([w104,w0,w3,w1,w2],[8,3,5,7,2,10,13,9,37,39,38,59,0]),([w24,w3,w1,w2],[2,3,1,5,38,6,8,9,77,10,42,0]),([w24,w0,w3,w1,w2],[2,3,5,9,6,8,38,10,77,42,37,0]),([w75,w0,w1,w2],[37,5,3,38,1,2,4,6,49,15,36,0]),([w43,w5,w0,w3,w1,w2],[8,1,2,3,7,4,11,6,10,14,36,0])]
noncomputable def s5_G5x9:=[([w7,w9,w0,w3,w2],[6,5,56,12,7,69,11,10,3,38,9,1,36,44,0]),([w19,w0,w1,w14,w2],[66,2,5,11,3,1,14,73,6,17,9,43,63,53,58,0]),([w4,w0,w1,w18,w2],[5,6,2,1,38,58,9,64,36,7,50,0]),([w22,w6,w0,w3,w1,w2],[2,8,3,9,5,11,7,19,1,10,38,42,0]),([w0,w208,w1,w2],[37,3,39,1,36,4,6,7,40,38,0]),([w19,w15,w0,w1,w2],[11,9,2,66,1,3,39,75,6,5,14,43,0]),([w13,w0,w1,w2],[4,1,3,6,37,7,2,49,9,5,41,36,0]),([w32,w0,w8,w1,w2],[9,3,6,12,37,7,74,53,2,41,39,40,0]),([w0,w8,w28,w1,w2],[1,12,2,41,3,39,8,6,5,7,40,37,53,71,0]),([w0,w8,w3,w28,w1,w2],[1,12,3,71,10,39,37,7,38,0]),([w0,w8,w1,w2],[4,9,3,1,37,39,2,7,41,36,53,40,0])]
noncomputable def s5_G5x10:=[([w38,w6,w0,w3,w1,w2],[10,5,2,9,36,3,11,45,40,13,4,39,0]),([w22,w0,w3,w1,w2],[2,1,9,10,5,7,8,13,4,11,6,37,40,46,42,0]),([w182,w6,w0,w3,w1,w2],[3,11,1,5,59,8,4,6,9,19,45,0]),([w164,w6,w0,w3,w1,w2],[10,9,8,1,5,59,11,2,4,6,19,45]),([w88,w6,w0,w3,w1,w2],[2,3,8,9,5,11,4,6,19,1,10,59,38,0]),([w6,w0,w8,w3,w1,w2],[3,11,1,59,9,39,37,6,36,0]),([w6,w0,w3,w1,w2],[2,3,11,8,1,39,59,9,46,36,0]),([w5,w19,w0,w1,w2],[1,4,8,3,39,67,5,2,7,14,66,43,37,0]),([w23,w0,w3,w1,w2],[2,9,10,5,7,4,8,12,36,1,37,40,39,38,0]),([w27,w5,w0,w1,w2],[1,4,3,7,8,2,50,43,67,37,0])]
noncomputable def s5_G5x11:=[([w12,w38,w0,w3,w1,w2],[9,3,2,5,36,55,40,1,12,39,0]),([w5,w0,w3,w1,w14,w2],[2,1,7,3,8,38,36,11,10,14,39,73,0]),([w6,w0,w8,w1,w2],[3,9,2,1,39,11,53,40,5,36,41,37,59,0]),([w6,w0,w3,w28,w1,w2],[2,3,1,8,5,39,46,6,10,36,59,0]),([w5,w0,w39,w3,w1,w2],[2,4,3,7,11,6,1,8,10,14,38,39,36,67,0])]
noncomputable def s5_G5x12:=[([w0,w106,w3,w1,w2],[1,8,3,4,11,59,36,5,37,38,0]),([w12,w3,w1,w14,w2],[2,63,10,5,36,1,3,13,4,12,9,38,42,0]),([w19,w6,w0,w1,w2],[11,3,2,1,39,59,9,36,14,5,43,66,0]),([w15,w0,w8,w1,w2],[3,9,2,53,1,39,14,6,7,37,40,41,75,0]),([w5,w0,w8,w3,w1,w2],[1,12,3,67,10,39,37,6,38,0]),([w22,w5,w0,w3,w1,w2],[2,1,8,3,7,4,9,5,10,14,36,0]),([w13,w5,w0,w1,w2],[1,12,3,7,2,8,49,41,67,0]),([w5,w0,w92,w3,w1,w2],[1,4,2,10,7,67,13,11,6,37,0])]
noncomputable def s5_G5x13:=[([w5,w38,w0,w3,w1,w2],[1,2,4,3,7,10,14,37,9,6,13,8,24,40,0]),([w5,w45,w0,w3,w1,w2],[1,8,4,3,7,37,9,6,13,2,25,10,14,40,38,39,0]),([w0,w34,w3,w1,w2],[1,2,11,4,3,36,38,82,37,40,0]),([w0,w3,w1,w57,w2],[1,2,5,7,4,3,39,13,10,8,37,40,36,0]),([w26,w5,w0,w3],[1,2,4,38,5,6,3,13,10,8,76,15,0])]
noncomputable def s5_G5x14:=[([w0,w8,w1,w14,w2],[53,2,3,1,7,6,63,17,5,9,41,73,37,39,0]),([w0,w8,w3,w1,w14,w2],[1,3,6,73,10,37,17,4,2,9,7,36,38,39,0]),([w44,w0,w3,w1,w14,w2],[1,3,6,13,10,63,5,17,4,26,9,53,37,40,0]),([w4,w0,w3,w1,w2,w58],[2,6,9,1,8,42,4,11,20,5,58,38,36,0]),([w4,w0,w3,w28,w2],[2,5,6,1,8,9,10,38,3,13,42,11,7,36,44,0]),([w15,w0,w8,w3,w1,w2],[3,9,1,75,10,39,45,36,0]),([w5,w0,w8,w1,w2],[1,12,2,3,39,8,67,41,7,53,37,40,0]),([w19,w0,w28,w1,w2],[1,4,2,43,3,39,8,71,6,5,14,66,0]),([w13,w5,w0,w3,w1,w2],[1,12,10,7,67,2,11,6,37,0])]
noncomputable def s5_G5x15:=[([w66,w0,w3,w1,w2],[1,2,3,4,9,75,37,14,38,39,0]),([w56,w0,w3,w1,w2],[1,2,9,10,4,7,38,13,14,8,37,40,36,0]),([w5,w6,w0,w3,w1,w2],[2,1,3,8,39,36,5,7,10,38,59,0]),([w15,w0,w3,w28,w1,w2],[8,3,1,2,6,39,57,5,10,7,36,75,0]),([w77,w0,w3,w1,w2],[1,2,11,4,67,38,14,37,36,0]),([w5,w0,w3,w1,w2],[1,2,4,67,7,10,39,38,8,36,37,0]),([w5,w23,w0,w3,w1,w2],[2,4,3,7,9,5,1,8,10,14,38,39,36,67,0])]
noncomputable def s5_G5x16:=[([w7,w6,w0,w3,w1,w2],[1,5,11,10,45,59,2,4,6,19,36,0]),([w7,w0,w1,w2],[5,7,1,38,37,2,10,4,48,49,36,40,0]),([w12,w7,w0,w1,w2],[49,10,4,5,12,2,48,1,3,18,37,74,38,55,0]),([w6,w0,w42,w3,w1,w2],[11,1,5,13,10,45,4,6,19,3,28,40,46,39,0]),([w12,w0,w42,w3,w1,w2],[10,8,4,5,11,49,1,6,2,18,3,28,55,40,36,0]),([w7,w33,w0,w1,w2],[5,7,10,12,37,11,69,48,2,38,49,40,0])]
noncomputable def s5_G5x17:=[([w7,w0,w1,w14,w2],[6,5,2,48,1,7,38,3,11,10,73,37,40,49,0]),([w4,w0,w42,w3,w2],[5,44,6,13,2,8,9,10,11,38,3,14,36,58,0]),([w4,w7,w0,w3,w2],[44,5,6,9,58,10,11,1,38,36,0]),([w30,w6,w3,w1,w2],[2,46,11,3,13,8,5,1,4,12,36,9,39,0]),([w30,w0,w8,w1,w2],[53,3,4,41,12,11,1,9,20,5,37,39,79,0]),([w44,w30,w0,w3,w1,w2],[4,3,6,8,10,37,5,1,9,2,20,26,7,36,41,40,39,0]),([w7,w5,w0,w3,w1,w2],[1,12,7,67,38,37,11,39,0]),([w82,w4,w0,w3,w1,w2],[2,5,7,8,9,6,4,11,1,20,58,39,0]),([w15,w0,w42,w3,w1,w2],[10,1,6,14,13,57,4,5,18,3,28,37,40,48,0]),([w7,w15,w0,w3,w1,w2],[1,6,10,75,37,2,4,5,18,7,36,39,38,0]),([w0,w1,w18,w2,w29],[1,4,2,50,7,38,8,70,9,11,3,64,0])]
noncomputable def s5_G5x18:=[([w0,w3,w1,w20,w2],[1,2,9,10,6,8,13,42,57,62,36,18,5,38,37,0]),([w0,w34,w3,w1],[1,38,36,2,11,3,4,82,37,40,0]),([w30,w0,w8,w3,w1,w2],[6,4,3,12,10,79,37,1,9,20,2,7,38,39,0]),([w0,w3,w219,w2],[2,36,5,38,39,3,6,4,12,1,37]),([w7,w15,w0,w1,w2],[48,2,6,1,7,10,49,3,5,18,75,38,37,57,0]),([w7,w9,w0,w2],[6,5,2,4,38,12,48,7,3,56,1,11,10,0]),([w4,w0,w3,w1,w2,w29],[2,7,1,8,9,38,42,11,14,36,58,0]),([w12,w5,w0,w3,w1],[2,4,3,14,5,39,8,10,7,12,6,1,36,55,38,0])]
noncomputable def s5_G5x19:=[([w5,w9,w0,w3,w2],[2,4,7,9,3,38,8,14,10,12,11,36,1,56,39,0]),([w5,w6,w0,w3,w1],[2,5,3,7,1,8,10,36,39,14,13,38,45,46,0]),([w31,w0,w3,w2],[1,39,3,36,2,7,4,14,37,83,6,0]),([w0,w1,w10,w2],[4,1,3,11,2,5,43,37,49,36,40,71,0]),([w7,w5,w0,w1,w2],[1,12,2,7,38,8,67,49,10,37,48,40,0]),([w0,w3,w1,w10,w2],[13,4,3,11,71,37,5,36,38,0]),([w7,w0,w1,w2,w54],[4,1,10,49,5,37,8,2,9,50,48,38,40,0])]
noncomputable def s5_G5x20:=[([w6,w0,w8,w3,w1],[45,9,11,5,59,6,7,1,39,36,0]),([w12,w0,w8,w3,w1],[3,55,9,12,74,7,6,1,39,14,5,45,36,0]),([w3,w1,w64,w2],[38,1,36,2,3,5,6,10,63,15,80,0]),([w7,w0,w3,w1,w14,w2],[6,5,1,73,7,38,44,36,0]),([w0,w3,w1,w235],[2,36,16,10,39,38,4,12,1,37,40]),([w6,w0,w8,w1],[2,3,9,6,1,7,53,11,39,45,40,36,59,0]),([w44,w6,w0,w3,w1],[3,45,13,8,11,2,9,5,6,7,14,39,36,59,0]),([w12,w0,w8,w1],[3,9,2,4,39,12,53,1,14,7,6,55,0]),([w0,w1,w17,w2],[4,9,3,1,2,6,12,41,40,50,36,37,0])]
noncomputable def s5_G5x21:=[([w186,w0,w1,w2],[37,5,3,36,38,1,11,4,40,39,0]),([w19,w30,w0,w1,w2],[43,4,11,66,3,79,6,1,9,20,5,39,41,0]),([w7,w6,w0,w1,w2],[2,10,8,5,1,11,49,48,45,46,3,19,59,0]),([w0,w207,w1,w2],[37,9,5,10,39,38,2,6,36]),([w0,w3,w1,w37,w2],[1,2,10,5,8,11,36,3,63,13,17,46,37,40,0]),([w12,w7,w0,w3,w1,w2],[10,4,5,12,11,55,74,1,6,2,18,39,0]),([w60,w3,w1,w2],[36,2,39,10,1,3,6,14,57,84,38,0]),([w0,w80,w1,w2],[37,9,10,39,1,2,4,6,7,36,41,40,0])]
noncomputable def s5_D5:=(BN (BN (BN (BN (BN (BL s5_G5x0) (BL s5_G5x1)) (BL s5_G5x2)) (BL s5_G5x3)) (BN (BL s5_G5x4) (BN (BL s5_G5x5) (BL s5_G5x6)))) (BN (BN (BL s5_G5x7) (BN (BN (BN (BL s5_G5x8) (BL s5_G5x9)) (BN (BL s5_G5x10) (BL s5_G5x11))) (BN (BN (BL s5_G5x12) (BL s5_G5x13)) (BN (BL s5_G5x14) (BL s5_G5x15))))) (BN (BN (BL s5_G5x16) (BL s5_G5x17)) (BN (BN (BL s5_G5x18) (BL s5_G5x19)) (BN (BL s5_G5x20) (BL s5_G5x21))))))
set_option maxHeartbeats 0 in theorem s5_C5x0 : K true s5_T s5_t 4 s5_D4 s5_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C5x1 : K true s5_T s5_t 4 s5_D4 s5_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C5x2 : K true s5_T s5_t 4 s5_D4 s5_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C5x3 : K true s5_T s5_t 4 s5_D4 s5_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C5x4 : K true s5_T s5_t 4 s5_D4 s5_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C5x5 : K true s5_T s5_t 4 s5_D4 s5_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C5x6 : K true s5_T s5_t 4 s5_D4 s5_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C5x7 : K true s5_T s5_t 4 s5_D4 s5_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C5x8 : K true s5_T s5_t 4 s5_D4 s5_G5x8 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C5x9 : K true s5_T s5_t 4 s5_D4 s5_G5x9 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C5x10 : K true s5_T s5_t 4 s5_D4 s5_G5x10 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C5x11 : K true s5_T s5_t 4 s5_D4 s5_G5x11 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C5x12 : K true s5_T s5_t 4 s5_D4 s5_G5x12 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C5x13 : K true s5_T s5_t 4 s5_D4 s5_G5x13 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C5x14 : K true s5_T s5_t 4 s5_D4 s5_G5x14 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C5x15 : K true s5_T s5_t 4 s5_D4 s5_G5x15 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C5x16 : K true s5_T s5_t 4 s5_D4 s5_G5x16 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C5x17 : K true s5_T s5_t 4 s5_D4 s5_G5x17 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C5x18 : K true s5_T s5_t 4 s5_D4 s5_G5x18 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C5x19 : K true s5_T s5_t 4 s5_D4 s5_G5x19 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C5x20 : K true s5_T s5_t 4 s5_D4 s5_G5x20 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C5x21 : K true s5_T s5_t 4 s5_D4 s5_G5x21 = true := rfl
theorem s5_I5 : LevelNT true s5_T 5 s5_D5 := (LN (LN (LN (LN (LN (LL s5_B s5_W s5_I4 s5_C5x0) (LL s5_B s5_W s5_I4 s5_C5x1)) (LL s5_B s5_W s5_I4 s5_C5x2)) (LL s5_B s5_W s5_I4 s5_C5x3)) (LN (LL s5_B s5_W s5_I4 s5_C5x4) (LN (LL s5_B s5_W s5_I4 s5_C5x5) (LL s5_B s5_W s5_I4 s5_C5x6)))) (LN (LN (LL s5_B s5_W s5_I4 s5_C5x7) (LN (LN (LN (LL s5_B s5_W s5_I4 s5_C5x8) (LL s5_B s5_W s5_I4 s5_C5x9)) (LN (LL s5_B s5_W s5_I4 s5_C5x10) (LL s5_B s5_W s5_I4 s5_C5x11))) (LN (LN (LL s5_B s5_W s5_I4 s5_C5x12) (LL s5_B s5_W s5_I4 s5_C5x13)) (LN (LL s5_B s5_W s5_I4 s5_C5x14) (LL s5_B s5_W s5_I4 s5_C5x15))))) (LN (LN (LL s5_B s5_W s5_I4 s5_C5x16) (LL s5_B s5_W s5_I4 s5_C5x17)) (LN (LN (LL s5_B s5_W s5_I4 s5_C5x18) (LL s5_B s5_W s5_I4 s5_C5x19)) (LN (LL s5_B s5_W s5_I4 s5_C5x20) (LL s5_B s5_W s5_I4 s5_C5x21))))))
noncomputable def s5_G6x0:=[([w0,w3,w1,w2,w29],[39,1,2,9,11,7,13,38,8,14,70,15,3,36,37,40,0]),([w0,w1,w18,w2],[4,1,5,6,9,3,40,2,7,38,10,36,0]),([w9,w0,w3,w1,w2],[38,7,5,2,4,9,8,69,36,1,17,40,37,39,0]),([w4,w0,w3,w1,w2],[2,5,6,8,9,1,38,58,36,7,20,37,39,0]),([w26,w0,w3,w1,w2],[38,1,39,13,11,9,5,6,2,8,3,7,85,36,40,37,0])]
noncomputable def s5_G6x1:=[([w38,w0,w3,w1,w2],[37,3,14,9,5,4,1,40,36,38,39,0]),([w45,w0,w3,w1,w2],[37,9,5,36,3,40,4,1,7,2,38,39,0]),([w0,w3,w28,w1,w2],[38,1,2,5,6,3,13,39,8,10,71,7,15,36,40,37,0]),([w19,w0,w1,w2],[11,4,1,3,40,5,14,8,9,39,2,6,0]),([w6,w0,w3,w1,w2],[2,3,11,8,1,5,39,59,36,9,19,37,38,0]),([w12,w0,w3,w1,w2],[39,3,2,4,5,8,9,10,74,36,1,18,40,37,38,0]),([w0,w8,w1,w2],[1,12,9,3,2,6,8,7,37,39,40,0]),([w0,w8,w3,w1,w2],[37,12,9,1,3,6,40,7,39,36,38,0]),([w44,w0,w3,w1,w2],[37,13,3,39,4,40,9,6,7,36,38,0]),([w15,w0,w3,w1,w2],[36,2,9,10,6,14,1,39,75,5,18,37,38,0]),([w0,w3,w1,w14,w2],[36,2,5,7,10,1,3,38,11,73,17,9,37,39,0]),([w5,w0,w3,w1,w2],[1,2,4,3,7,67,39,38,8,10,14,36,37,40,0])]
noncomputable def s5_G6x2:=[([w0,w42,w3,w1,w2],[37,13,14,38,5,40,10,4,11,36,39,0]),([w7,w0,w1,w2],[1,12,6,5,10,2,7,8,11,37,40,38,0]),([w30,w0,w3,w1,w2],[36,2,5,38,3,11,6,4,79,1,9,20,40,37,39,0]),([w7,w0,w3,w1,w2],[37,12,5,1,7,10,40,11,38,36,39,0]),([w0,w3,w1,w2,w35],[36,2,9,10,39,6,14,4,81,19,1,5,37,40,38,0])]
noncomputable def s5_D6:=(BN (BL s5_G6x0) (BN (BL s5_G6x1) (BL s5_G6x2)))
set_option maxHeartbeats 0 in theorem s5_C6x0 : K true s5_T s5_t 5 s5_D5 s5_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C6x1 : K true s5_T s5_t 5 s5_D5 s5_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C6x2 : K true s5_T s5_t 5 s5_D5 s5_G6x2 = true := rfl
theorem s5_I6 : LevelNT true s5_T 6 s5_D6 := (LN (LL s5_B s5_W s5_I5 s5_C6x0) (LN (LL s5_B s5_W s5_I5 s5_C6x1) (LL s5_B s5_W s5_I5 s5_C6x2)))
noncomputable def s5_G7x0:=[([w0,w3,w1,w2],[1,2,9,10,5,7,4,13,8,40,0])]
noncomputable def s5_D7:=(BL s5_G7x0)
theorem s5_C7x0 : K true s5_T s5_t 6 s5_D6 s5_G7x0 = true := rfl
theorem s5_I7 : LevelNT true s5_T 7 s5_D7 := (LL s5_B s5_W s5_I6 s5_C7x0)
theorem s5_L : LowN true s5_R s5_T 8 := lowSearchT s5_B s5_I7 5 (rfl)
def stop_T : Nat := 0x4c6e2a004c6e2a004c6e2a004c6e2a00
def stop_R : List Nat := [0,1,2,3,4]
def stop_E : List (Nat × Nat × Nat) := [(0,8,9),(1,13,15),(2,11,15),(3,1,9),(4,1,17)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,8,[4,3,1,0])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) stop_B s5_B s5_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def stop_t : Tabs := (1,0,stop_C.map (mkCut true stop_Z),RE,RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D7 : BTree StP := BL []
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := levelEmpty
noncomputable def stop_G8x0:=[([w0,w3,w1,w2,w236],[1])]
noncomputable def stop_D8:=(BL stop_G8x0)
theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LL stop_B stop_W stop_I7 stop_C8x0)
theorem stop_L : LowN true stop_R stop_T 9 := lowSearchT stop_B stop_I8 48 (rfl)

def target (x : Fin 5 → Bool) : Bool := (1282288128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4]
def graphF : Sig := W 101593332218949831681464997494565775872
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = false := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  have heq : graphF = graph := by decide +kernel
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using heq
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨17, by omega⟩ ⟨25, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨25, by omega⟩ ⟨27, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨27, by omega⟩ ⟨31, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨17, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨25, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨27, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨31, by omega⟩ graphF = false := by decide +kernel
def sample (r : Row) (i : Fin 5) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 5 => theInputs.getD i.val zero) = theInputs := rfl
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
    (computes : ∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates theInputs).getD C.output zero = graphF := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let r : Row := ⟨j, hj⟩
  exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = target x) :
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
theorem excludes (low : LowN true [0,1,2,3,4] stop_T 9) :
    ∀ k, k < 9 → ¬Live true graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 5 target t) : 11 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hnot : 2 ≤ C.gates.countP isNot := two_drops_implies_two_nots
    (fun g hg => (legal g hg).1) hle01 hle12 hle23 hT0 hT1 hT2 hT3 (goal_eq C legal correct)
  have hpart := countP_part isNot C.gates
  obtain ⟨k, hk, run⟩ := physical_true C legal correct
  exact excludes stop_L k (by omega) run
end Cof0


namespace Cof1
abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
def w0:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w1:=0xcccccccccccccccccccccccccccccccc
def w2:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w3:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w4:=0xfafafafafafafafafafafafafafafafa
def w5:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w6:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w7:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w8:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w9:=0x22222222222222222222222222222222
def w10:=0xffccffccffccffccffccffccffccffcc
def w11:=0xfa00fa00fa00fa00fa00fa00fa00fa
def w12:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w13:=0x88888888888888888888888888888888
def w14:=0x44444444444444444444444444444444
def w15:=0xf000f000f000f000f000f000f000f000
def w16:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w17:=0x33003300330033003300330033003300
def w18:=0xfefefefefefefefefefefefefefefefe
def w19:=0xffff0000ffff0000ffff0000ffff0000
def w20:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w21:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w22:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w23:=0xf000f000f000f000f000f000f000f0
def w24:=0x50505050505050505050505050505050
def w25:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w26:=0x30303030303030303030303030303030
def w27:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w28:=0xcececececececececececececececece
def w29:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w30:=0xf800f800f800f800f800f800f800f8
def w31:=0xfe00fe00fe00fe00fe00fe00fe00fe
def w32:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def w33:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w34:=0x32323232323232323232323232323232
def w35:=0x54545454545454545454545454545454
def w36:=0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w37:=0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
def w38:=0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w39:=0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w40:=0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w41:=0xfa00fa00fa00fa00fa00fa00fa00fa00
def w42:=0xfc00fc00fc00fc00fc00fc00fc00fc00
def w43:=0xf000f000f000f000f000f000f000f00
def w44:=0xf0f00000f0f00000f0f00000f0f0000
def w45:=0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w46:=0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w47:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w48:=0xccfcccfcccfcccfcccfcccfcccfcccfc
def w49:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w50:=0xf030f030f030f030f030f030f030f030
def w51:=0xf0faf0faf0faf0faf0faf0faf0faf0fa
def w52:=0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w53:=0xff0aff0aff0aff0aff0aff0aff0aff0a
def w54:=0xff0cff0cff0cff0cff0cff0cff0cff0c
def w55:=0xff88ff88ff88ff88ff88ff88ff88ff88
def w56:=0xfffafffafffafffafffafffafffafffa
def w57:=0xfffcfffcfffcfffcfffcfffcfffcfffc
def w58:=0x300030003000300030003000300030
def w59:=0xee00ee00ee00ee00ee00ee00ee00ee
def w60:=0x2020202020202020202020202020202
def w61:=0x4040404040404040404040404040404
def w62:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w63:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc
def w64:=0xeee0eee0eee0eee0eee0eee0eee0eee
def w65:=0x30003000300030003000300030003000
def w66:=0x30f030f030f030f030f030f030f030f0
def w67:=0x33223322332233223322332233223322
def w68:=0x33303330333033303330333033303330
def w69:=0x33330000333300003333000033330000
def w70:=0x33cc33cc33cc33cc33cc33cc33cc33cc
def w71:=0x3f003f003f003f003f003f003f003f00
def w72:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w73:=0x55445544554455445544554455445544
def w74:=0x55505550555055505550555055505550
def w75:=0x66666666666666666666666666666666
def w76:=0x70707070707070707070707070707070
def w77:=0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
def w78:=0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
def w79:=0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
def w80:=0xafaaafaaafaaafaaafaaafaaafaaafaa
def w81:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w82:=0xbabababababababababababababababa
def w83:=0xc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0
def w84:=0xcccc0000cccc0000cccc0000cccc0000
def w85:=0xcceecceecceecceecceecceecceeccee
def w86:=0xcf00cf00cf00cf00cf00cf00cf00cf00
def w87:=0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w88:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w89:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
def w90:=0xf222f222f222f222f222f222f222f222
def w91:=0xf3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0
def w92:=0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w93:=0xfcccfcccfcccfcccfcccfcccfcccfccc
def w94:=0xff02ff02ff02ff02ff02ff02ff02ff02
def w95:=0xff04ff04ff04ff04ff04ff04ff04ff04
def w96:=0xff22ff22ff22ff22ff22ff22ff22ff22
def w97:=0xff30ff30ff30ff30ff30ff30ff30ff30
def w98:=0xff44ff44ff44ff44ff44ff44ff44ff44
def w99:=0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
def w100:=0xffeeffeeffeeffeeffeeffeeffeeffee
def w101:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w102:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def s1_T : Nat := 0xbcbcbcbcbcbcbcbcbcbcbcbcbcbcbcbc
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,10,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RN (RL (2,1)) (RL (2,0))) (RL (5,6))) (RN (RL (3,6)) (RL (5,1)))) (RN (RN (RN (RL (4,1)) (RL (7,6))) (RL (2,6))) (RN (RL (3,1)) (RL (4,6))))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D0 : BTree StP := BL []
theorem s1_I0 : LevelNT true s1_T 0 s1_D0 := levelEmpty
noncomputable def s1_G1x0:=[([w76,w1],[1,3,2]),([w72,w0],[1,3,2])]
noncomputable def s1_D1:=(BL s1_G1x0)
theorem s1_C1x0 : K true s1_T s1_t 0 s1_D0 s1_G1x0 = true := rfl
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := (LL s1_B s1_W s1_I0 s1_C1x0)
noncomputable def s1_G2x0:=[([w21,w1,w0],[1,5,7,3,2,0]),([w24,w1,w0],[1,8,2]),([w13,w1,w0],[2,4,3,5,1,0]),([w14,w1,w0],[2,6,1])]
noncomputable def s1_D2:=(BL s1_G2x0)
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LL s1_B s1_W s1_I1 s1_C2x0)
noncomputable def s1_G3x0:=[([w2,w1,w0],[9,10,6,7,4,8,0])]
noncomputable def s1_D3:=(BL s1_G3x0)
theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearchT s1_B s1_I3 63 (rfl)
def s2_T : Nat := 0xbebebebebebebebebebebebebebebebe
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,7,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (1,0)) (RL (4,0))) (RN (RL (5,6)) (RL (2,6)))) (RN (RN (RL (2,0)) (RL (7,6))) (RL (4,6)))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D0 : BTree StP := BL []
theorem s2_I0 : LevelNT true s2_T 0 s2_D0 := levelEmpty
noncomputable def s2_G1x0:=[([w14,w4],[1,3,2]),([w24,w6],[1,3,5])]
noncomputable def s2_D1:=(BL s2_G1x0)
theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := rfl
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0:=[([w2,w1,w4],[2,4,3,1,0]),([w24,w2,w1],[2,4,6,1,0]),([w2,w6,w0],[5,1,3,4,2,0]),([w14,w2,w0],[5,3,2,4,1,0])]
noncomputable def s2_D2:=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0:=[([w2,w1,w0],[1,6,2,5,4,7,0])]
noncomputable def s2_D3:=(BL s2_G3x0)
theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,4,s3_C.map (mkCut true s3_Z),(RN (RN (RL (1,0)) (RL (5,4))) (RN (RL (2,0)) (RL (5,7)))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D1 : BTree StP := BL []
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := levelEmpty
noncomputable def s3_G2x0:=[([w2,w1,w0],[1,2,4,3])]
noncomputable def s3_D2:=(BL s3_G2x0)
theorem s3_C2x0 : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_C2x0)
theorem s3_L : LowN true s3_R s3_T 3 := lowSearchT s3_B s3_I2 63 (rfl)
def s4_T : Nat := 0xef60ef60ef60ef60ef60ef60ef60ef6
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[3,0,1]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[2,0,1]),(0x55555555555555555555555555555555,3,[1,2,3]),(0x33333333333333333333333333333333,3,[0,2,3])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s4_B s1_B s1_L rfl,mkSlice (w:=0) s4_B s2_B s2_L rfl,mkSlice (w:=0) s4_B s3_B s3_L rfl,mkSlice (w:=0) s4_B s3_B s3_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (2,[])) (RL (1,[(3,0,1)]))) (RL (1,[(1,0,1)]))) (RN (RN (RL (0,[])) (RL (0,[(0,0,1)]))) (RL (0,[(3,0,1)])))) (RN (RN (RN (RL (3,[])) (RL (1,[(3,0,2)]))) (RL (1,[(1,0,2)]))) (RN (RN (RL (1,[])) (RL (0,[(0,0,2)]))) (RL (0,[(3,0,2)])))))
def s4_t : Tabs := (12,22,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RN (RN (RL (7,3)) (RL (6,13))) (RL (1,0))) (RN (RN (RL (1,3)) (RL (5,3))) (RL (11,8)))) (RN (RN (RN (RL (4,12)) (RL (10,0))) (RL (4,0))) (RN (RL (9,8)) (RL (5,13))))) (RN (RN (RN (RN (RL (2,3)) (RL (1,8))) (RL (2,0))) (RN (RN (RL (10,14)) (RL (7,8))) (RL (2,8)))) (RN (RN (RN (RL (11,3)) (RL (6,3))) (RL (10,8))) (RN (RL (9,13)) (RL (6,14)))))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D0 : BTree StP := BL []
theorem s4_I0 : LevelNT true s4_T 0 s4_D0 := levelEmpty
noncomputable def s4_G1x0:=[([w30,w16],[2,1,23])]
noncomputable def s4_D1:=(BL s4_G1x0)
theorem s4_C1x0 : K true s4_T s4_t 0 s4_D0 s4_G1x0 = true := rfl
theorem s4_I1 : LevelNT true s4_T 1 s4_D1 := (LL s4_B s4_W s4_I0 s4_C1x0)
noncomputable def s4_G2x0:=[([w11,w16,w1],[2,3,7,5,10]),([w12,w16,w2],[5,3,6,2,9]),([w16,w40,w3],[2,1,7,22,0]),([w30,w6,w0],[9,2,3,1,0])]
noncomputable def s4_D2:=(BL s4_G2x0)
set_option maxHeartbeats 0 in theorem s4_C2x0 : K true s4_T s4_t 1 s4_D1 s4_G2x0 = true := rfl
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := (LL s4_B s4_W s4_I1 s4_C2x0)
noncomputable def s4_G3x0:=[([w12,w35,w2,w0],[5,3,1,6,2]),([w16,w13,w0,w3],[2,4,3,13,1,9,11,0]),([w32,w2,w5,w3],[1,4,10,3,5,12,25]),([w31,w2,w0,w5],[7,3,2,1,6,12,8,26]),([w12,w8,w2,w5],[9,2,11,12,24,25]),([w33,w1,w4,w3],[1,4,9,3,2,7,25]),([w7,w1,w52,w3],[2,7,11,6,3,16]),([w12,w2,w6,w0],[5,3,1,6,9,12,0]),([w12,w14,w2,w0],[16,5,1,6,2]),([w8,w2,w51,w3],[5,3,7,8,14,9,17,23,25]),([w45,w0,w18,w3],[4,3,2,1,6,13,11,9,7])]
noncomputable def s4_G3x1:=[([w30,w2,w1,w0],[9,10,1,6,8,25,23,24,0]),([w16,w2,w5,w3],[5,1,4,3,11,25,0]),([w6,w0,w40,w3],[9,3,4,2,1,13,23,0]),([w12,w2,w0,w18],[3,5,2,10,1,6,9,0])]
noncomputable def s4_G3x2:=[([w2,w29,w5,w3],[2,4,10,8,3,24,25]),([w75,w6,w0,w3],[6,11,17,3,23]),([w32,w1,w4,w3],[10,1,4,5,3,11,7]),([w2,w0,w5,w94],[2,7,1,6,5,8,12,10]),([w33,w2,w5,w3],[9,1,12,7,3,2,14,24]),([w11,w1,w6,w0],[2,1,8,7,9,10,5,24,0]),([w11,w9,w1,w0],[15,2,1,8,5]),([w11,w34,w1,w0],[2,3,1,8,5]),([w7,w1,w41,w4],[10,5,4,3,6,26]),([w46,w0,w18,w3],[4,3,2,1,6,13,11,9,7]),([w11,w7,w1,w4],[10,5,11,7,23,25])]
noncomputable def s4_G3x3:=[([w1,w39,w4,w3],[5,4,9,3,13,2,7,23,25]),([w31,w2,w1,w0],[2,5,1,3,7,6,10,8]),([w11,w1,w0,w18],[3,2,5,9,1,8,10,0]),([w13,w0,w18,w3],[4,3,2,1,6,13,11,9,7]),([w6,w0,w3,w55],[9,1,7,11,6,23]),([w16,w1,w4,w3],[2,1,4,3,11,25,0]),([w8,w2,w42,w5],[9,2,4,3,8,26]),([w31,w1,w0,w4],[3,5,7,1,8,2,10,6]),([w1,w0,w4,w95],[5,14,1,8,2,6,7,9])]
noncomputable def s4_D3:=(BN (BN (BL s4_G3x0) (BL s4_G3x1)) (BN (BL s4_G3x2) (BL s4_G3x3)))
set_option maxHeartbeats 0 in theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x1 : K true s4_T s4_t 2 s4_D2 s4_G3x1 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x2 : K true s4_T s4_t 2 s4_D2 s4_G3x2 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x3 : K true s4_T s4_t 2 s4_D2 s4_G3x3 = true := rfl
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LN (LN (LL s4_B s4_W s4_I2 s4_C3x0) (LL s4_B s4_W s4_I2 s4_C3x1)) (LN (LL s4_B s4_W s4_I2 s4_C3x2) (LL s4_B s4_W s4_I2 s4_C3x3)))
noncomputable def s4_G4x0:=[([w32,w2,w1,w0,w3],[5,7,3,4,10,11,1,25,26,0]),([w2,w1,w0,w39,w3],[5,9,4,3,6,24,13,2,25,0]),([w7,w1,w6,w0,w3],[4,3,5,6,11,23,9,1]),([w7,w14,w1,w0,w3],[3,5,6,11,16,7,2,1,9,23])]
noncomputable def s4_G4x1:=[([w25,w2,w0,w5,w3],[1,6,5,12,9,4,3,7,17,8]),([w13,w2,w0,w5,w3],[4,1,6,9,10,2,24,5,7,12,0]),([w2,w6,w0,w5,w3],[4,3,5,1,2,6,23,24,25,0]),([w9,w2,w0,w5,w3],[3,1,10,15,6,5,2,13,12,24,25,0]),([w14,w2,w0,w5,w3],[16,6,1,5,7,2,24,10,9,23,0]),([w2,w0,w5,w3,w22],[1,5,6,12,10,7,18,4,9,8,3,25,0]),([w2,w0,w5,w18,w3],[4,2,3,5,1,6,9,8,23,28,0]),([w68,w2,w1,w0,w3],[7,1,2,8,4,3,12,6]),([w2,w0,w5,w3,w10],[9,1,12,7,6,26,2,24,25,0]),([w20,w2,w0,w5,w3],[2,7,1,6,3,10,4,12,24,26]),([w2,w1,w0,w52,w3],[2,12,16,7,1,24,30,0])]
noncomputable def s4_G4x2:=[([w35,w2,w0,w5,w3],[4,3,6,1,5,2,9,13,8,23,0]),([w12,w2,w1,w0,w3],[2,1,7,8,12,28,3,6]),([w2,w1,w28,w0,w3],[2,1,4,3,11,23,5,24]),([w7,w38,w1,w0,w3],[3,6,11,16,7,2,5,8,9,23]),([w12,w2,w1,w0],[9,4,12,1,2,6,30,8,28,23,0])]
noncomputable def s4_G4x3:=[([w2,w0,w42,w5],[9,6,1,3,4,2,10,5,34,28,11,12,30,0]),([w2,w1,w0,w42,w5],[9,4,3,2,1,6,21,10,11,30,0]),([w2,w1,w0,w3,w57],[9,1,2,8,3,4,6,10,11,30]),([w7,w1,w0,w3,w22],[5,6,11,12,7,10,1,9,4,23]),([w20,w7,w1,w0,w3],[2,6,7,11,10,4,1,3,12,19,25,0]),([w7,w1,w0,w3,w10],[2,11,6,7,9,1,14,12,4,10,3]),([w2,w1,w0,w40,w3],[7,10,3,4,1,23,24,25,26,0]),([w16,w2,w1,w0,w3],[4,3,2,5,11,1,25,24,23,0]),([w2,w1,w0,w3,w53],[5,8,7,11,12,10,23,4,6,26])]
noncomputable def s4_G4x4:=[([w2,w1,w0,w29,w3],[2,4,3,10,8,23,13,5,25,0]),([w11,w2,w1,w0,w4],[10,5,1,8,20,7,6,23,25,26,0]),([w7,w1,w28,w0,w3],[4,3,6,11,23,5,1,24]),([w12,w2,w0,w5,w3],[9,1,6,2,7,3,8,28,12]),([w8,w2,w37,w0,w3],[4,3,8,11,24,2,1,23]),([w8,w2,w0,w3,w10],[2,8,11,7,14,9,1,10,24,26]),([w11,w2,w1,w0],[7,10,4,1,5,6,29,8,27,24,0]),([w8,w2,w0,w3,w22],[5,8,11,12,10,1,4,7,18,9,3]),([w2,w1,w0,w3,w54],[2,8,11,7,6,9,14,24,4,26]),([w45,w2,w0,w5,w3],[3,4,1,6,10,2,5,9,11,12,0]),([w60,w2,w0,w5,w3],[3,2,4,10,9,5,1,6,13,11,12,28,0])]
noncomputable def s4_G4x5:=[([w13,w6,w0,w3],[1,4,3,11,2,9,7,6,13,23,0]),([w2,w1,w6,w0,w3],[1,4,3,11,23,24]),([w25,w1,w6,w0,w3],[1,8,5,3,7,23,9,4,17,11,26]),([w34,w1,w0,w4,w3],[4,3,8,1,2,5,10,13,6,24,0]),([w2,w1,w85,w0,w3],[2,1,7,8,4,3,23]),([w8,w2,w5,w3],[2,7,3,4,11,8,1,6,25,0]),([w20,w2,w6,w0,w3],[1,6,2,15,3,11,24,10,4]),([w2,w79,w1,w0,w3],[1,4,3,6,24,2,23]),([w59,w2,w1,w0,w3],[1,7,2,8,5,12,6,4]),([w1,w0,w4,w3,w56],[10,5,4,3,1,8,6,18,7,26,29,0]),([w11,w1,w0,w4],[10,5,8,1,3,4,7,27,29,6,0])]
noncomputable def s4_G4x6:=[([w25,w1,w0,w4,w3],[5,1,8,10,3,9,4,14,7,23,26]),([w34,w2,w1,w0,w3],[3,4,2,1,8,5,10,13,6,23,25]),([w2,w1,w0,w3,w56],[10,7,1,5,6,3,4,9,8,11,29]),([w67,w2,w1,w0,w3],[8,2,1,7,4,15,5,6]),([w35,w2,w1,w0,w3],[3,4,5,1,6,2,9,13,8,23,25]),([w73,w2,w1,w0,w3],[6,5,1,12,4,16,2,8]),([w1,w0,w41,w4],[10,8,1,3,4,5,9,2,33,27,11,7,29,0]),([w2,w1,w0,w41,w4],[10,4,3,5,1,20,9,8,11,29,0]),([w2,w1,w0,w51,w3],[5,7,15,1,10,23,29,14,0]),([w12,w2,w1,w0,w5],[9,2,1,6,21,12,8,24,25,26,0])]
noncomputable def s4_G4x7:=[([w20,w1,w0,w4,w3],[1,8,2,7,10,4,3,12,19,6]),([w13,w1,w0,w4,w3],[4,3,1,8,9,5,2,10,7,23,0]),([w1,w6,w0,w4,w3],[4,3,2,1,5,8,24,23,25,0]),([w9,w1,w0,w4,w3],[15,8,1,2,10,5,23,9,14,24,0]),([w14,w1,w0,w4,w3],[3,1,9,16,8,2,5,13,7,23,25,0]),([w7,w1,w4,w3],[5,12,3,4,11,6,1,8,25,0]),([w2,w0,w5,w3,w57],[9,2,3,1,6,7,8,14,12,26,30,0])]
noncomputable def s4_G4x8:=[([w25,w8,w2,w0,w3],[5,8,11,3,7,23,9,4,1,14,17,25,0]),([w11,w2,w1,w0,w3],[5,7,1,6,12,27,3,8]),([w12,w2,w0,w5],[9,2,6,1,3,4,12,28,30,8,0]),([w74,w2,w1,w0,w3],[12,1,6,4,3,10,7,2,9,8]),([w8,w36,w2,w0,w3],[3,8,11,15,10,5,2,6,14,24])]
noncomputable def s4_G4x9:=[([w2,w1,w0,w3,w100],[1,11,7,2,6,5,12,9,10,3]),([w7,w1,w0,w3,w53],[5,6,11,12,10,23,8,4,26]),([w1,w6,w0,w3,w22],[1,11,4,2,15,7,5,23,24,26]),([w2,w1,w0,w18,w3],[4,3,2,5,1,6,9,8,10,11,26,0]),([w2,w1,w0,w3,w96],[2,1,7,8,10,12,23]),([w9,w1,w0,w3,w22],[8,1,10,13,7,11,5,9,23,26]),([w11,w1,w0,w4,w3],[10,1,8,5,12,3,6,27,7]),([w33,w2,w1,w0,w3],[2,12,4,3,9,11,1,25,26,0])]
noncomputable def s4_G4x10:=[([w2,w6,w0,w3,w10],[1,11,4,5,2,12,6,17,24,23,26]),([w2,w1,w0,w3,w98],[5,9,1,6,7,24,13,14,26]),([w14,w2,w0,w3,w10],[6,1,9,7,14,11,2,10,24,26]),([w2,w1,w0,w3,w55],[1,7,11,9,4,24,6,26,23,0]),([w8,w2,w0,w3,w54],[2,8,11,7,9,24,6,4,26])]
noncomputable def s4_G4x11:=[([w8,w2,w6,w0,w3],[4,3,2,8,11,24,10,1]),([w8,w9,w2,w0,w3],[3,2,8,11,15,10,5,1,14,24]),([w46,w1,w0,w4,w3],[3,4,1,8,9,5,2,10,11,7,0]),([w1,w0,w4,w18,w3],[4,5,3,2,1,8,10,6,24,27,0]),([w61,w1,w0,w4,w3],[3,5,4,9,10,2,1,8,13,11,7,27,0]),([w1,w0,w4,w3,w22],[10,1,7,12,8,26,5,23,25,0]),([w2,w37,w1,w0,w3],[1,4,3,11,2,24,23]),([w1,w0,w4,w3,w10],[8,2,1,7,9,14,12,4,10,6,3,25,0])]
noncomputable def s4_D4:=(BN (BN (BN (BL s4_G4x0) (BN (BL s4_G4x1) (BL s4_G4x2))) (BL s4_G4x3)) (BN (BN (BL s4_G4x4) (BN (BL s4_G4x5) (BN (BL s4_G4x6) (BL s4_G4x7)))) (BN (BL s4_G4x8) (BN (BN (BL s4_G4x9) (BL s4_G4x10)) (BL s4_G4x11)))))
set_option maxHeartbeats 0 in theorem s4_C4x0 : K true s4_T s4_t 3 s4_D3 s4_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x1 : K true s4_T s4_t 3 s4_D3 s4_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x2 : K true s4_T s4_t 3 s4_D3 s4_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x3 : K true s4_T s4_t 3 s4_D3 s4_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x4 : K true s4_T s4_t 3 s4_D3 s4_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x5 : K true s4_T s4_t 3 s4_D3 s4_G4x5 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x6 : K true s4_T s4_t 3 s4_D3 s4_G4x6 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x7 : K true s4_T s4_t 3 s4_D3 s4_G4x7 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x8 : K true s4_T s4_t 3 s4_D3 s4_G4x8 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x9 : K true s4_T s4_t 3 s4_D3 s4_G4x9 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x10 : K true s4_T s4_t 3 s4_D3 s4_G4x10 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x11 : K true s4_T s4_t 3 s4_D3 s4_G4x11 = true := rfl
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := (LN (LN (LN (LL s4_B s4_W s4_I3 s4_C4x0) (LN (LL s4_B s4_W s4_I3 s4_C4x1) (LL s4_B s4_W s4_I3 s4_C4x2))) (LL s4_B s4_W s4_I3 s4_C4x3)) (LN (LN (LL s4_B s4_W s4_I3 s4_C4x4) (LN (LL s4_B s4_W s4_I3 s4_C4x5) (LN (LL s4_B s4_W s4_I3 s4_C4x6) (LL s4_B s4_W s4_I3 s4_C4x7)))) (LN (LL s4_B s4_W s4_I3 s4_C4x8) (LN (LN (LL s4_B s4_W s4_I3 s4_C4x9) (LL s4_B s4_W s4_I3 s4_C4x10)) (LL s4_B s4_W s4_I3 s4_C4x11)))))
noncomputable def s4_G5x0:=[([w2,w1,w0,w3,w101],[9,10,8,7,12,6,15,25,16,2,5,26,23,24,0]),([w2,w0,w5,w3],[9,3,4,5,12,25,1,6,2,7,28,8,0]),([w2,w1,w0,w5,w3],[9,3,4,2,1,6,25,7,28,24,23,26,0]),([w7,w2,w1,w0,w3],[5,4,3,12,6,11,23,25,1,31,24,0]),([w7,w1,w0,w3],[5,4,3,12,25,9,6,11,2,7,23,1,31,0])]
noncomputable def s4_G5x1:=[([w8,w2,w0,w3],[9,4,3,25,5,12,8,11,2,7,24,1,32,0]),([w13,w2,w1,w0,w3],[1,4,3,6,10,9,24,7,2,23,5,12,25,26,0]),([w2,w1,w6,w0,w3],[1,4,3,11,2,5,6,24,23,25,26,0]),([w9,w2,w1,w0,w3],[8,15,1,4,23,2,10,12,5,13,24,25,26,0]),([w14,w2,w1,w0,w3],[6,16,1,4,24,5,9,7,2,13,23,25,26,0]),([w8,w2,w1,w0,w3],[2,4,3,7,8,11,24,25,1,32,23,0]),([w25,w2,w1,w0,w3],[5,1,8,23,16,7,3,26,4,29,24,0]),([w2,w1,w0,w3,w10],[9,6,11,2,4,12,16,26,1,24,23,25,0]),([w20,w2,w1,w0,w3],[2,1,7,6,12,15,24,26,4,3,30,23,0]),([w2,w1,w0,w3,w22],[10,1,11,5,4,7,15,26,23,24,25,0]),([w1,w0,w4,w3],[10,3,4,9,25,1,8,2,7,5,12,27,6,0]),([w2,w1,w0,w4,w3],[10,3,4,5,1,8,25,12,27,23,24,26,0])]
noncomputable def s4_D5:=(BN (BL s4_G5x0) (BL s4_G5x1))
set_option maxHeartbeats 0 in theorem s4_C5x0 : K true s4_T s4_t 4 s4_D4 s4_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x1 : K true s4_T s4_t 4 s4_D4 s4_G5x1 = true := rfl
theorem s4_I5 : LevelNT true s4_T 5 s4_D5 := (LN (LL s4_B s4_W s4_I4 s4_C5x0) (LL s4_B s4_W s4_I4 s4_C5x1))
noncomputable def s4_G6x0:=[([w2,w1,w0,w3],[9,10,6,3,4,8,2,26,5,7,12,25,0])]
noncomputable def s4_D6:=(BL s4_G6x0)
theorem s4_C6x0 : K true s4_T s4_t 5 s4_D5 s4_G6x0 = true := rfl
theorem s4_I6 : LevelNT true s4_T 6 s4_D6 := (LL s4_B s4_W s4_I5 s4_C6x0)
theorem s4_L : LowN true s4_R s4_T 7 := lowSearchT s4_B s4_I6 5 (rfl)
def s5_T : Nat := 0x6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  intro s hs; cases hs
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s5_t : Tabs := (0,5,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RL (1,0)) (RL (3,7))) (RL (2,0))) (RN (RL (6,7)) (RL (5,7)))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D0 : BTree StP := BL []
theorem s5_I0 : LevelNT true s5_T 0 s5_D0 := levelEmpty
noncomputable def s5_G1x0:=[([w2,w38],[1,2]),([w36,w1],[1,2])]
noncomputable def s5_D1:=(BL s5_G1x0)
theorem s5_C1x0 : K true s5_T s5_t 0 s5_D0 s5_G1x0 = true := rfl
theorem s5_I1 : LevelNT true s5_T 1 s5_D1 := (LL s5_B s5_W s5_I0 s5_C1x0)
noncomputable def s5_G2x0:=[([w8,w2,w1],[1,2,5,3,0]),([w2,w27,w1],[1,2,4]),([w21,w2,w1],[3,4,2]),([w7,w2,w1],[3,4,1,5,0])]
noncomputable def s5_D2:=(BL s5_G2x0)
set_option maxHeartbeats 0 in theorem s5_C2x0 : K true s5_T s5_t 1 s5_D1 s5_G2x0 = true := rfl
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := (LL s5_B s5_W s5_I1 s5_C2x0)
noncomputable def s5_G3x0:=[([w2,w1,w0],[1,2,3,4,5,0])]
noncomputable def s5_D3:=(BL s5_G3x0)
theorem s5_C3x0 : K true s5_T s5_t 2 s5_D2 s5_G3x0 = true := rfl
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := (LL s5_B s5_W s5_I2 s5_C3x0)
theorem s5_L : LowN true s5_R s5_T 4 := lowSearchT s5_B s5_I3 63 (rfl)
def s6_T : Nat := 0x3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  intro s hs; cases hs
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s6_t : Tabs := (0,7,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RL (1,0)) (RL (3,6))) (RN (RL (5,6)) (RL (3,7)))) (RN (RN (RL (2,0)) (RL (5,7))) (RL (4,0)))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D0 : BTree StP := BL []
theorem s6_I0 : LevelNT true s6_T 0 s6_D0 := levelEmpty
noncomputable def s6_G1x0:=[([w28,w0],[1,3]),([w1,w29],[1,3,2])]
noncomputable def s6_D1:=(BL s6_G1x0)
theorem s6_C1x0 : K true s6_T s6_t 0 s6_D0 s6_G1x0 = true := rfl
theorem s6_I1 : LevelNT true s6_T 1 s6_D1 := (LL s6_B s6_W s6_I0 s6_C1x0)
noncomputable def s6_G2x0:=[([w7,w1,w0],[2,3,1,5,0]),([w1,w0,w4],[2,3,4]),([w1,w6,w0],[4,5,2]),([w9,w1,w0],[4,5,3,1,0])]
noncomputable def s6_D2:=(BL s6_G2x0)
set_option maxHeartbeats 0 in theorem s6_C2x0 : K true s6_T s6_t 1 s6_D1 s6_G2x0 = true := rfl
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := (LL s6_B s6_W s6_I1 s6_C2x0)
noncomputable def s6_G3x0:=[([w2,w1,w0],[1,2,6,4,7,0])]
noncomputable def s6_D3:=(BL s6_G3x0)
theorem s6_C3x0 : K true s6_T s6_t 2 s6_D2 s6_G3x0 = true := rfl
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := (LL s6_B s6_W s6_I2 s6_C3x0)
theorem s6_L : LowN true s6_R s6_T 4 := lowSearchT s6_B s6_I3 63 (rfl)
def s7_T : Nat := 0xacacacacacacacacacacacacacacacac
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := []
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  intro s hs; cases hs
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s7_t : Tabs := (0,6,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RL (2,1)) (RL (5,1))) (RL (3,6))) (RN (RN (RL (2,0)) (RL (2,4))) (RL (5,4)))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D1 : BTree StP := BL []
theorem s7_I1 : LevelNT true s7_T 1 s7_D1 := levelEmpty
noncomputable def s7_G2x0:=[([w2,w1,w0],[2,4,5,1,3,6])]
noncomputable def s7_D2:=(BL s7_G2x0)
theorem s7_C2x0 : K true s7_T s7_t 1 s7_D1 s7_G2x0 = true := rfl
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := (LL s7_B s7_W s7_I1 s7_C2x0)
theorem s7_L : LowN true s7_R s7_T 3 := lowSearchT s7_B s7_I2 63 (rfl)
def s8_T : Nat := 0x3dec3dec3dec3dec3dec3dec3dec3dec
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0x55555555555555555555555555555555,4,[1,3,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3]),(0x33333333333333333333333333333333,3,[2,3,0])]
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s8_B s5_B s5_L rfl,mkSlice (w:=0) s8_B s5_B s5_L rfl,mkSlice (w:=4) s8_B s6_B s6_L rfl,mkSlice (w:=0) s8_B s7_B s7_L rfl,by simp⟩
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (3,[])) (RL (0,[(2,0,2),(3,3,1)]))) (RN (RL (2,[(1,0,1)])) (RL (0,[(2,1,2)])))) (RN (RN (RL (1,[])) (RL (1,[(0,1,2)]))) (RL (1,[(0,0,2)])))) (RN (RN (RN (RL (2,[])) (RL (0,[(2,0,2)]))) (RL (2,[(2,0,1)]))) (RN (RN (RL (0,[])) (RL (0,[(0,1,2)]))) (RL (0,[(0,0,2)])))))
def s8_t : Tabs := (13,23,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RN (RN (RL (8,9)) (RL (8,4))) (RL (12,4))) (RN (RN (RL (8,0)) (RL (6,14))) (RL (10,14)))) (RN (RN (RN (RL (2,0)) (RL (12,0))) (RL (6,4))) (RN (RN (RL (2,1)) (RL (11,15))) (RL (3,9))))) (RN (RN (RN (RN (RL (5,4)) (RL (3,1))) (RL (11,14))) (RN (RN (RL (12,14)) (RL (10,0))) (RL (13,14)))) (RN (RN (RN (RL (5,1)) (RL (11,9))) (RL (7,15))) (RN (RL (13,9)) (RL (7,14)))))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D2 : BTree StP := BL []
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := levelEmpty
noncomputable def s8_G3x0:=[([w64,w1,w0,w3],[4,14,7,9,10,5,27,25]),([w1,w0,w90,w3],[3,14,1,4,8,25]),([w48,w6,w0,w3],[7,1,2,14,5,16]),([w70,w2,w0,w3],[3,2,1,4,8,24])]
noncomputable def s8_D3:=(BL s8_G3x0)
set_option maxHeartbeats 0 in theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := rfl
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LL s8_B s8_W s8_I2 s8_C3x0)
noncomputable def s8_G4x0:=[([w23,w2,w1,w0,w10],[1,2,6,5,15,12,4,3,25,24]),([w23,w17,w2,w1,w0],[1,2,11,3,5,9,4,15,7,25]),([w2,w83,w1,w0,w3],[3,2,1,5,11,7,4,15,8,19,24,25]),([w9,w26,w1,w0,w3],[5,1,2,9,16,7,10,6,24]),([w2,w1,w50,w0,w3],[3,1,2,6,9,5,7,24]),([w2,w1,w48,w0,w3],[2,8,12,5,13,1,11,3,0]),([w26,w1,w6,w0,w3],[5,1,2,9,7,14,3,10,15,24]),([w58,w2,w1,w0,w3],[2,1,3,6,5,11,4,9,7,8,19]),([w2,w1,w0,w3,w97],[3,2,6,8,1,7,17,9,5,26,27,24,25]),([w23,w1,w6,w0,w3],[7,1,2,14,4,9,3,5,10,19,24,0]),([w23,w9,w1,w0,w3],[2,1,11,3,6,4,9,7,5,10,19]),([w66,w2,w1,w0,w3],[5,3,2,1,9,11,7,15,24])]
noncomputable def s8_G4x1:=[([w2,w1,w0,w3,w99],[3,2,4,1,6,8,7,24]),([w26,w2,w1,w15,w3],[1,4,3,2,13,5,17,7,10,15,25,24])]
noncomputable def s8_G4x2:=[([w1,w6,w15,w0,w3],[14,7,2,1,3,10,9,17,5,4,27,0]),([w9,w1,w15,w0,w3],[2,6,3,1,7,10,9,17,5,4,26,0]),([w65,w2,w1,w0,w3],[2,3,4,1,5,6,8,9,7,11,15,17,26,27]),([w62,w1,w15,w0,w3],[3,14,2,1,7,13,9,17,5,4,27]),([w9,w17,w1,w0,w3],[10,4,2,1,8,7,6,24,16]),([w17,w1,w6,w0,w3],[4,1,2,8,10,14,24,3,16]),([w17,w2,w1,w0,w3],[4,2,1,8,3,6,7,11,12,24]),([w2,w1,w15,w0,w10],[2,6,15,1,4,16,21,3,8,9,5,25]),([w20,w17,w2,w0,w3],[2,4,1,8,3,7,11,12,24,0]),([w71,w2,w1,w0,w3],[3,4,1,2,8,6,24,7,11,12]),([w2,w1,w86,w0,w3],[3,2,4,1,20,11,5,9,19,25,24])]
noncomputable def s8_G4x3:=[([w1,w15,w0,w92,w3],[3,14,1,5,4,10,16,17,25,26]),([w2,w1,w0,w93,w3],[2,4,13,5,12,14,6,3,27,26]),([w1,w6,w0,w3,w10],[10,4,1,2,6,24,16,7]),([w9,w1,w0,w3,w10],[10,4,2,1,14,24,16,3]),([w2,w1,w0,w3,w10],[2,4,13,1,6,14,12,3,24]),([w23,w2,w1,w15,w3],[1,3,2,6,11,25,7,10,13]),([w2,w1,w89,w0,w3],[3,2,6,5,1,7,8,4,17,27,26,25,24]),([w17,w2,w1,w15,w0],[2,5,3,1,21,11,15,25,7,16,8,24]),([w2,w1,w50,w3],[18,6,1,5,8,2,9,24,26,32,25]),([w2,w47,w0,w3,w10],[2,4,13,1,14,6,12,24,0]),([w17,w2,w0,w3,w10],[2,1,4,8,24])]
noncomputable def s8_D4:=(BN (BL s8_G4x0) (BN (BN (BL s8_G4x1) (BL s8_G4x2)) (BL s8_G4x3)))
set_option maxHeartbeats 0 in theorem s8_C4x0 : K true s8_T s8_t 3 s8_D3 s8_G4x0 = true := rfl
theorem s8_C4x1 : K true s8_T s8_t 3 s8_D3 s8_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s8_C4x2 : K true s8_T s8_t 3 s8_D3 s8_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s8_C4x3 : K true s8_T s8_t 3 s8_D3 s8_G4x3 = true := rfl
theorem s8_I4 : LevelNT true s8_T 4 s8_D4 := (LN (LL s8_B s8_W s8_I3 s8_C4x0) (LN (LN (LL s8_B s8_W s8_I3 s8_C4x1) (LL s8_B s8_W s8_I3 s8_C4x2)) (LL s8_B s8_W s8_I3 s8_C4x3)))
noncomputable def s8_G5x0:=[([w2,w27,w1,w0,w3],[1,12,5,18,4,24,2,3,25,13,20,8,26,27,30,0]),([w1,w6,w0,w3],[4,16,5,10,27,7,14,1,2,24,28,26,0]),([w9,w1,w0,w3],[4,10,16,5,26,3,6,1,2,24,29,27,0]),([w2,w1,w15,w0,w3],[2,3,6,1,4,5,25,18,35,26,8,24,27,34,0]),([w2,w1,w0,w3,w10],[2,13,4,1,6,21,20,12,24,15,3,26,27,25,0]),([w17,w2,w1,w0,w3],[2,4,1,13,3,21,8,18,12,11,24,6,22,26,27,25,0]),([w2,w47,w1,w0,w3],[1,13,4,18,5,24,2,11,9,31,6,12,15,26,27,25,0]),([w20,w2,w1,w0,w3],[1,13,4,24,2,20,5,6,9,3,12,33,22,26,25,27,0]),([w26,w2,w1,w0,w3],[1,5,2,12,3,13,20,9,25,24,23,26,27,0]),([w23,w2,w1,w0,w3],[1,3,2,11,5,13,8,18,6,25,36,4,26,24,0])]
noncomputable def s8_D5:=(BL s8_G5x0)
set_option maxHeartbeats 0 in theorem s8_C5x0 : K true s8_T s8_t 4 s8_D4 s8_G5x0 = true := rfl
theorem s8_I5 : LevelNT true s8_T 5 s8_D5 := (LL s8_B s8_W s8_I4 s8_C5x0)
noncomputable def s8_G6x0:=[([w2,w1,w0,w3],[2,3,4,13,5,12,1,6,27,26,25,7,0])]
noncomputable def s8_D6:=(BL s8_G6x0)
theorem s8_C6x0 : K true s8_T s8_t 5 s8_D5 s8_G6x0 = true := rfl
theorem s8_I6 : LevelNT true s8_T 6 s8_D6 := (LL s8_B s8_W s8_I5 s8_C6x0)
theorem s8_L : LowN true s8_R s8_T 7 := lowSearchT s8_B s8_I6 5 (rfl)
def s9_T : Nat := 0x28282828282828282828282828282828
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := []
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  intro s hs; cases hs
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s9_t : Tabs := (0,8,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RL (5,4)) (RL (5,2))) (RN (RL (3,1)) (RL (5,1)))) (RN (RN (RL (3,2)) (RL (3,4))) (RN (RL (5,7)) (RL (3,7))))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D0 : BTree StP := BL []
theorem s9_I0 : LevelNT true s9_T 0 s9_D0 := levelEmpty
noncomputable def s9_G1x0:=[([w13,w21],[1,4,2]),([w7,w9],[1,3])]
noncomputable def s9_D1:=(BL s9_G1x0)
theorem s9_C1x0 : K true s9_T s9_t 0 s9_D0 s9_G1x0 = true := rfl
theorem s9_I1 : LevelNT true s9_T 1 s9_D1 := (LL s9_B s9_W s9_I0 s9_C1x0)
noncomputable def s9_G2x0:=[([w21,w2,w1],[3,4,1,2,0]),([w7,w2,w1],[4,3,2,1,0]),([w13,w2,w0],[3,4,1,2,5,0]),([w9,w2,w0],[3,4,2,1,6,0])]
noncomputable def s9_D2:=(BL s9_G2x0)
set_option maxHeartbeats 0 in theorem s9_C2x0 : K true s9_T s9_t 1 s9_D1 s9_G2x0 = true := rfl
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := (LL s9_B s9_W s9_I1 s9_C2x0)
noncomputable def s9_G3x0:=[([w2,w1,w0],[1,2,3,7,4,8,0])]
noncomputable def s9_D3:=(BL s9_G3x0)
theorem s9_C3x0 : K true s9_T s9_t 2 s9_D2 s9_G3x0 = true := rfl
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := (LL s9_B s9_W s9_I2 s9_C3x0)
theorem s9_L : LowN true s9_R s9_T 4 := lowSearchT s9_B s9_I3 63 (rfl)
def s10_T : Nat := 0xace0ace0ace0ace0ace0ace0ace0ace0
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[0,2,3]),(0x55555555555555555555555555555555,4,[1,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,3,[0,1,2])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s10_B s1_B s1_L rfl,mkSlice (w:=0) s10_B s9_B s9_L rfl,mkSlice (w:=8) s10_B s7_B s7_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (1,[])) (RL (2,[]))) (RN (RL (0,[])) (RL (0,[(3,0,1)]))))
def s10_t : Tabs := (4,13,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RN (RL (5,4)) (RL (10,2))) (RN (RL (15,14)) (RL (5,9)))) (RN (RN (RL (5,1)) (RL (10,3))) (RL (13,9)))) (RN (RN (RN (RL (6,4)) (RL (6,3))) (RL (6,14))) (RN (RN (RL (10,9)) (RL (7,3))) (RL (10,8))))),RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D2 : BTree StP := BL []
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := levelEmpty
noncomputable def s10_G3x0:=[([w63,w2,w0,w3],[1,3,2,5,7,4,12,10,15]),([w80,w1,w0,w3],[1,4,2,3,6,11,14])]
noncomputable def s10_D3:=(BL s10_G3x0)
theorem s10_C3x0 : K true s10_T s10_t 2 s10_D2 s10_G3x0 = true := rfl
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := (LL s10_B s10_W s10_I2 s10_C3x0)
noncomputable def s10_G4x0:=[([w2,w1,w15,w0,w3],[1,2,5,8,3,10,7,6,13,9,15,0]),([w24,w1,w0,w3],[4,2,11,6,1,5,3,12,7,14,17]),([w43,w2,w1,w0,w3],[1,2,8,3,16,9,4,10,14,0])]
noncomputable def s10_D4:=(BL s10_G4x0)
set_option maxHeartbeats 0 in theorem s10_C4x0 : K true s10_T s10_t 3 s10_D3 s10_G4x0 = true := rfl
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := (LL s10_B s10_W s10_I3 s10_C4x0)
noncomputable def s10_G5x0:=[([w2,w1,w0,w3],[1,15,3,14,7,2,8,5,9,6,16,0])]
noncomputable def s10_D5:=(BL s10_G5x0)
theorem s10_C5x0 : K true s10_T s10_t 4 s10_D4 s10_G5x0 = true := rfl
theorem s10_I5 : LevelNT true s10_T 5 s10_D5 := (LL s10_B s10_W s10_I4 s10_C5x0)
theorem s10_L : LowN true s10_R s10_T 6 := lowSearchT s10_B s10_I5 5 (rfl)
def s11_T : Nat := 0x2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := []
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  intro s hs; cases hs
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s11_t : Tabs := (0,8,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RL (2,1)) (RL (2,0))) (RN (RL (5,1)) (RL (3,6)))) (RN (RN (RL (5,4)) (RL (5,6))) (RN (RL (5,7)) (RL (2,6))))),RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D0 : BTree StP := BL []
theorem s11_I0 : LevelNT true s11_T 0 s11_D0 := levelEmpty
noncomputable def s11_G1x0:=[([w49,w0],[1,2]),([w1,w88],[1,6])]
noncomputable def s11_D1:=(BL s11_G1x0)
theorem s11_C1x0 : K true s11_T s11_t 0 s11_D0 s11_G1x0 = true := rfl
theorem s11_I1 : LevelNT true s11_T 1 s11_D1 := (LL s11_B s11_W s11_I0 s11_C1x0)
noncomputable def s11_G2x0:=[([w21,w1,w0],[1,4,3]),([w24,w1,w0],[1,4,2,7,0]),([w1,w6,w0],[3,5,1,6,2,0]),([w9,w1,w0],[7,3,1])]
noncomputable def s11_D2:=(BL s11_G2x0)
set_option maxHeartbeats 0 in theorem s11_C2x0 : K true s11_T s11_t 1 s11_D1 s11_G2x0 = true := rfl
theorem s11_I2 : LevelNT true s11_T 2 s11_D2 := (LL s11_B s11_W s11_I1 s11_C2x0)
noncomputable def s11_G3x0:=[([w2,w1,w0],[2,5,4,8,3,0])]
noncomputable def s11_D3:=(BL s11_G3x0)
theorem s11_C3x0 : K true s11_T s11_t 2 s11_D2 s11_G3x0 = true := rfl
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := (LL s11_B s11_W s11_I2 s11_C3x0)
theorem s11_L : LowN true s11_R s11_T 4 := lowSearchT s11_B s11_I3 63 (rfl)
def s12_T : Nat := 0xefa0efa0efa0efa0efa0efa0efa0efa
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s12_B s11_B s11_L rfl,by simp⟩
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s12_t : Tabs := (1,0,s12_C.map (mkCut true s12_Z),RE,RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D3 : BTree StP := BL []
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := levelEmpty
noncomputable def s12_G4x0:=[([w2,w1,w0,w3],[1])]
noncomputable def s12_D4:=(BL s12_G4x0)
theorem s12_C4x0 : K true s12_T s12_t 3 s12_D3 s12_G4x0 = true := rfl
theorem s12_I4 : LevelNT true s12_T 4 s12_D4 := (LL s12_B s12_W s12_I3 s12_C4x0)
theorem s12_L : LowN true s12_R s12_T 5 := lowSearchT s12_B s12_I4 5 (rfl)
def s13_T : Nat := 0x2cec2cec2cec2cec2cec2cec2cec2cec
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s13_B s5_B s5_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s13_t : Tabs := (1,0,s13_C.map (mkCut true s13_Z),RE,RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D3 : BTree StP := BL []
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := levelEmpty
noncomputable def s13_G4x0:=[([w2,w1,w0,w3],[1])]
noncomputable def s13_D4:=(BL s13_G4x0)
theorem s13_C4x0 : K true s13_T s13_t 3 s13_D3 s13_G4x0 = true := rfl
theorem s13_I4 : LevelNT true s13_T 4 s13_D4 := (LL s13_B s13_W s13_I3 s13_C4x0)
theorem s13_L : LowN true s13_R s13_T 5 := lowSearchT s13_B s13_I4 5 (rfl)
def s14_T : Nat := 0x7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := []
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  intro s hs; cases hs
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s14_t : Tabs := (0,9,s14_C.map (mkCut true s14_Z),(RN (RN (RN (RN (RL (1,0)) (RL (6,0))) (RL (4,0))) (RN (RL (6,7)) (RL (3,0)))) (RN (RN (RL (2,0)) (RL (3,7))) (RN (RL (5,7)) (RL (5,0))))),RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D1 : BTree StP := BL []
theorem s14_I1 : LevelNT true s14_T 1 s14_D1 := levelEmpty
noncomputable def s14_G2x0:=[([w2,w28,w0],[2,3,5,6,1]),([w77,w1,w0],[1,3,2,6,5]),([w2,w1,w29],[2,4,3,5,1]),([w2,w1,w87],[1,3,2,6,4])]
noncomputable def s14_G2x1:=[([w78,w2,w0],[1,4,2,6,5]),([w37,w1,w0],[1,3,5,6]),([w2,w81,w1],[1,6,4,2,3]),([w21,w1,w4],[2,4,8]),([w36,w1,w0],[1,3,2,4]),([w2,w1,w39],[1,3,5,4,2]),([w2,w49,w0],[1,3,2,4]),([w2,w27,w5],[1,3,9]),([w2,w38,w0],[1,3,2,4]),([w82,w1,w0],[1,3,2,4]),([w13,w6,w0],[5,6,7])]
noncomputable def s14_D2:=(BN (BL s14_G2x0) (BL s14_G2x1))
set_option maxHeartbeats 0 in theorem s14_C2x0 : K true s14_T s14_t 1 s14_D1 s14_G2x0 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C2x1 : K true s14_T s14_t 1 s14_D1 s14_G2x1 = true := rfl
theorem s14_I2 : LevelNT true s14_T 2 s14_D2 := (LN (LL s14_B s14_W s14_I1 s14_C2x0) (LL s14_B s14_W s14_I1 s14_C2x1))
noncomputable def s14_G3x0:=[([w21,w2,w1,w0],[2,4,3,6,5,1,0]),([w7,w2,w1,w0],[2,4,1,6,3,5,8,0]),([w24,w2,w1,w0],[2,4,3,5,1,6,8,0]),([w2,w1,w0,w4],[2,4,3,6,1,5,0]),([w26,w2,w1,w0],[1,3,4,5,2,6,9,0]),([w2,w1,w0,w5],[1,3,4,6,2,5,0]),([w2,w27,w1,w0],[1,3,4,6,5,2,0]),([w8,w2,w1,w0],[1,3,2,6,5,4,9,0]),([w13,w2,w1,w0],[5,6,3,4,2,1,0]),([w2,w1,w6,w0],[5,6,3,4,1,2,0]),([w9,w2,w1,w0],[5,6,1,4,2,3,7,0]),([w14,w2,w1,w0],[5,6,3,2,1,4,7,0])]
noncomputable def s14_D3:=(BL s14_G3x0)
set_option maxHeartbeats 0 in theorem s14_C3x0 : K true s14_T s14_t 2 s14_D2 s14_G3x0 = true := rfl
theorem s14_I3 : LevelNT true s14_T 3 s14_D3 := (LL s14_B s14_W s14_I2 s14_C3x0)
noncomputable def s14_G4x0:=[([w2,w1,w0],[1,3,2,4,5,6,0])]
noncomputable def s14_D4:=(BL s14_G4x0)
theorem s14_C4x0 : K true s14_T s14_t 3 s14_D3 s14_G4x0 = true := rfl
theorem s14_I4 : LevelNT true s14_T 4 s14_D4 := (LL s14_B s14_W s14_I3 s14_C4x0)
theorem s14_L : LowN true s14_R s14_T 5 := lowSearchT s14_B s14_I4 63 (rfl)
def s15_T : Nat := 0x3dfc3dfc3dfc3dfc3dfc3dfc3dfc3dfc
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,0,8)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0x55555555555555555555555555555555,5,[1,2,3])]
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s15_B s14_B s14_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s15_t : Tabs := (1,0,s15_C.map (mkCut true s15_Z),RE,RE)
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s15_D4 : BTree StP := BL []
theorem s15_I4 : LevelNT true s15_T 4 s15_D4 := levelEmpty
noncomputable def s15_G5x0:=[([w2,w1,w0,w3],[1])]
noncomputable def s15_D5:=(BL s15_G5x0)
theorem s15_C5x0 : K true s15_T s15_t 4 s15_D4 s15_G5x0 = true := rfl
theorem s15_I5 : LevelNT true s15_T 5 s15_D5 := (LL s15_B s15_W s15_I4 s15_C5x0)
theorem s15_L : LowN true s15_R s15_T 6 := lowSearchT s15_B s15_I5 5 (rfl)
def s16_T : Nat := 0xaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeea
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s16_Y : ∀ s ∈ s16_Z, SliceN true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s16_B s9_B s9_L rfl,by simp⟩
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s16_t : Tabs := (1,0,s16_C.map (mkCut true s16_Z),RE,RE)
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s16_D3 : BTree StP := BL []
theorem s16_I3 : LevelNT true s16_T 3 s16_D3 := levelEmpty
noncomputable def s16_G4x0:=[([w2,w1,w0,w3],[1])]
noncomputable def s16_D4:=(BL s16_G4x0)
theorem s16_C4x0 : K true s16_T s16_t 3 s16_D3 s16_G4x0 = true := rfl
theorem s16_I4 : LevelNT true s16_T 4 s16_D4 := (LL s16_B s16_W s16_I3 s16_C4x0)
theorem s16_L : LowN true s16_R s16_T 5 := lowSearchT s16_B s16_I4 5 (rfl)
def s17_T : Nat := 0x2eec2eec2eec2eec2eec2eec2eec2eec
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1,2,3])]
theorem s17_Y : ∀ s ∈ s17_Z, SliceN true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s17_B s14_B s14_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s17_t : Tabs := (1,0,s17_C.map (mkCut true s17_Z),RE,RE)
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s17_D4 : BTree StP := BL []
theorem s17_I4 : LevelNT true s17_T 4 s17_D4 := levelEmpty
noncomputable def s17_G5x0:=[([w2,w1,w0,w3],[1])]
noncomputable def s17_D5:=(BL s17_G5x0)
theorem s17_C5x0 : K true s17_T s17_t 4 s17_D4 s17_G5x0 = true := rfl
theorem s17_I5 : LevelNT true s17_T 5 s17_D5 := (LL s17_B s17_W s17_I4 s17_C5x0)
theorem s17_L : LowN true s17_R s17_T 6 := lowSearchT s17_B s17_I5 5 (rfl)
def stop_T : Nat := 0x7c7e7a707c7e7a707c7e7a707c7e7a70
def stop_R : List Nat := [0,1,2,3,4]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,1,9),(4,1,17)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[3,4,2,1]),(0xff00ff00ff00ff00ff00ff00ff00ff00,7,[4,2,1,0]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[1,0,4,3]),(0xcccccccccccccccccccccccccccccccc,5,[4,3,2,0]),(0xffff0000ffff0000ffff0000ffff,5,[3,2,0,1]),(0xffff0000ffff0000ffff0000ffff0000,6,[3,1,2,0]),(0x33333333333333333333333333333333,5,[2,0,3,4]),(0x3030303030303030303030303030303,4,[0,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,6,[4,2,0,1]),(0xff000000ff000000ff000000ff0000,5,[0,1,2]),(0xcccc0000cccc0000cccc0000cccc,4,[3,2,0])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) stop_B s4_B s4_L rfl,mkSlice (w:=8) stop_B s8_B s8_L rfl,mkSlice (w:=0) stop_B s10_B s10_L rfl,mkSlice (w:=2) stop_B s12_B s12_L rfl,mkSlice (w:=0) stop_B s13_B s13_L rfl,mkSlice (w:=16) stop_B s15_B s15_L rfl,mkSlice (w:=0) stop_B s16_B s16_L rfl,mkSlice (w:=0) stop_B s9_B s9_L rfl,mkSlice (w:=0) stop_B s17_B s17_L rfl,mkSlice (w:=16) stop_B s14_B s14_L rfl,mkSlice (w:=2) stop_B s11_B s11_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (5,[])) (RL (0,[(2,1,3)]))) (RL (8,[]))) (RN (RN (RL (3,[])) (RL (0,[(1,2,3)]))) (RL (0,[(3,2,3)])))) (RN (RN (RN (RL (1,[])) (RL (2,[(3,0,2)]))) (RL (10,[]))) (RN (RN (RL (9,[])) (RL (0,[(1,1,2)]))) (RL (0,[(0,1,3)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (0,[(2,1,3),(1,4,2)]))) (RL (0,[(2,1,2)]))) (RN (RN (RL (7,[])) (RL (0,[(2,0,2)]))) (RL (1,[(1,1,2)])))) (RN (RN (RN (RL (4,[])) (RL (1,[(2,0,2)]))) (RL (1,[(3,1,2)]))) (RN (RN (RL (6,[])) (RL (1,[(2,0,1)]))) (RL (0,[]))))))
def stop_t : Tabs := (24,23,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RL (9,8)) (RL (19,23))) (RL (11,3))) (RN (RN (RL (17,16)) (RL (22,23))) (RL (6,2)))) (RN (RN (RN (RL (4,0)) (RL (13,15))) (RL (20,16))) (RN (RN (RL (9,1)) (RL (6,10))) (RL (14,10))))) (RN (RN (RN (RN (RL (6,7)) (RL (29,25))) (RL (17,25))) (RN (RN (RL (18,2)) (RL (11,10))) (RL (21,23)))) (RN (RN (RN (RL (5,7)) (RL (26,10))) (RL (17,1))) (RN (RL (18,16)) (RL (19,7)))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D5 : BTree StP := BL []
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := levelEmpty
noncomputable def stop_G6x0:=[([w2,w1,w0,w91,w3,w19],[29,2,7,10,18,1,20,28,41,11,6,5,27,32,26])]
noncomputable def stop_D6:=(BL stop_G6x0)
theorem stop_C6x0 : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LL stop_B stop_W stop_I5 stop_C6x0)
noncomputable def stop_G7x0:=[([w2,w1,w0,w5,w3,w19],[28,1,7,12,25,37,44,13,5,4,17,14,3,10,27,24]),([w2,w1,w0,w3,w102],[30,1,19,18,8,46,9,2,12,25,6,16,3,29,26]),([w44,w2,w1,w0,w3,w19],[34,30,5,33,8,7,2,27,25,1,3,23,24,26]),([w8,w2,w1,w0,w3,w19],[31,22,9,6,36,35,25,3,5,4,11,14,10,28,27,24]),([w2,w84,w1,w0,w3,w19],[29,21,27,17,38,19,1,24,4,15,26,32,31,28]),([w43,w2,w1,w0,w19],[30,1,13,4,45,9,8,25,7,6,2,3,26,24,29]),([w69,w2,w1,w0,w3,w19],[30,28,1,11,7,40,15,4,5,2,42,43,24,31,27,0]),([w44,w2,w1,w0,w3],[1,4,10,47,8,33,6,2,34,3,25,5,31,24])]
noncomputable def stop_D7:=(BL stop_G7x0)
set_option maxHeartbeats 0 in theorem stop_C7x0 : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LL stop_B stop_W stop_I6 stop_C7x0)
noncomputable def stop_G8x0:=[([w2,w1,w0,w3,w19],[1,8,3,26,12,4,39,2,7,6,24,13,25,9,16,0])]
noncomputable def stop_D8:=(BL stop_G8x0)
theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LL stop_B stop_W stop_I7 stop_C8x0)
theorem stop_L : LowN true stop_R stop_T 9 := lowSearchT stop_B stop_I8 48 (rfl)

def target (x : Fin 5 → Bool) : Bool := (2088663664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4]
def graphF : Sig := W 165480984247559847697499670335207668336
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = false := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  have heq : graphF = graph := by decide +kernel
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using heq
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨17, by omega⟩ ⟨25, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨25, by omega⟩ ⟨29, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨29, by omega⟩ ⟨31, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨17, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨25, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨29, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨31, by omega⟩ graphF = false := by decide +kernel
def sample (r : Row) (i : Fin 5) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 5 => theInputs.getD i.val zero) = theInputs := rfl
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
    (computes : ∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates theInputs).getD C.output zero = graphF := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let r : Row := ⟨j, hj⟩
  exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = target x) :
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
theorem excludes (low : LowN true [0,1,2,3,4] stop_T 9) :
    ∀ k, k < 9 → ¬Live true graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 5 target t) : 11 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hnot : 2 ≤ C.gates.countP isNot := two_drops_implies_two_nots
    (fun g hg => (legal g hg).1) hle01 hle12 hle23 hT0 hT1 hT2 hT3 (goal_eq C legal correct)
  have hpart := countP_part isNot C.gates
  obtain ⟨k, hk, run⟩ := physical_true C legal correct
  exact excludes stop_L k (by omega) run
end Cof1


namespace Main
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def target (x : Fin 6 → Bool) : Bool := (8416232570146680832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def swap : Fin 6 → Fin 6 := ![0, 1, 5, 2, 3, 4]
def tableWitness : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [0, 9]⟩, ⟨.not, [11]⟩, ⟨.not, [13]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [8, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 target 13 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower (t : ℕ) (h : HasCircuitSize 6 target t) : 13 ≤ t := by
  have permuted := Transfer.relabel_size swap target t h
  obtain ⟨b, s', save, step⟩ := Transfer.gate_elim_two 5
    (fun x : Fin 6 → Bool => target (x ∘ swap)) t
    (by refine ⟨![false, false, true, false, false, false], ?_⟩; decide +kernel)
    (by
      intro b
      cases b
      · refine ⟨![false, false, false, false, false], ![true, false, false, true, false], ?_⟩; decide +kernel
      · refine ⟨![false, false, false, false, false], ![false, false, true, false, false], ?_⟩; decide +kernel)
    permuted
  cases b
  · have eq : (fun y : Fin 5 → Bool => target ((Fin.snoc y false) ∘ swap)) = Cof0.target :=
      funext (by decide +kernel)
    rw [eq] at step
    have base := Cof0.lower s' step
    omega
  · have eq : (fun y : Fin 5 → Bool => target ((Fin.snoc y true) ∘ swap)) = Cof1.target :=
      funext (by decide +kernel)
    rw [eq] at step
    have base := Cof1.lower s' step
    omega

end Main

end PEqualNP.Outside.V_meta_127854__k13

theorem PEqualNP.Outside.V_meta_127854__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8416232570146680832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8416232570146680832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127854__k13.Main.upper, PEqualNP.Outside.V_meta_127854__k13.Main.lower⟩
