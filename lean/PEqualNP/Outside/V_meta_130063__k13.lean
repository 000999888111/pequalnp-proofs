import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130063__k13

open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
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
def bit (i : Fin 64) (a : Sig) : Bool := a.getLsbD i.val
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
abbrev Row := Fin 64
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
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 0xffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | 5 => 0xffffffff00000000
  | _ => 0x0000000000000000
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
theorem W_inj {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^64 := h.1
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
  (List.range 64).all (fun r => let q := rowOf vs w r
    Nat.blt q 64 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 64).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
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
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 64 && Nat.blt p.2 64 && T.testBit p.1 && !(T.testBit p.2)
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
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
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
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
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
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^64) (q : KwD)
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
    have fw : ∀ p n, findW l p n < 2^64 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 64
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
    let v := Nat.land (Nat.xor (Nat.shiftRight x 13) (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 43) (Nat.shiftRight x 59)))) 63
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
  | [x] => Nat.blt x (2^64)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^64 := by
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
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^64 := by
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
        · have l1 : p.1 < 2^64 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^64 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^64 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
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
      (Nat.land (Nat.xor (Nat.shiftRight x 13) (Nat.xor (Nat.shiftRight x 29)
        (Nat.xor (Nat.shiftRight x 43) (Nat.shiftRight x 59)))) 63)) 63) fun acc' =>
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
    (hr1 : ∀ r : Row, wiresLe r ⟨63, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨63, by omega⟩ T = false)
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
  have hrw1 : ∀ r : Row, wiresLe r ⟨63, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨63, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨63, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨63, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨63, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨63, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨63, by omega⟩ h = true := by
      cases hb : bit ⟨63, by omega⟩ h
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
    · have hle_r : wiresLe r ⟨63, by omega⟩ (w1 ++ [neg h]) :=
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
    have := congrArg (bit ⟨63, by omega⟩) h_eq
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
-- Generic verifier adapted from b-chase's V_meta_127691__k13 (Apache-2.0).
-- All row-specific search states, hints and circuit gates are regenerated.
theorem phaseSlice {R T R' G E' d L vs w} {flip : Bool}
    (hB : baseOK G R' E' = true) (hL : LowN true R' G L)
    (h : sliceChk R (if flip then Nat.xor T full else T) R' G d vs w = true) :
    SliceN true R T (d,L,vs) := by
  have b := baseOK_ok hB
  simp only [sliceChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', List.any_eq_true, Nat.blt_eq, List.contains_eq_mem,
    decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  let v := restrictRows f (observe (W T))
  have e : (if flip then inv v else v) = observe (W G) := by
    funext r
    have eq := (hr r.val r.isLt).2
    change (if flip then Nat.xor T full else T).testBit (f r).val = G.testBit r.val at eq
    have hf : full.testBit (f r).val = true := by rw [← bit_W (f r) full, W_full, bit_one]
    have obs : v r = T.testBit (f r).val := bit_W _ _
    change (if flip then inv v else v) r = bit r (W G)
    rw [bit_W, ← eq]
    cases flip
    · exact obs
    · change Bool.not (v r) = (Nat.xor T full).testBit (f r).val
      rw [obs, tb_xor, hf]
      cases T.testBit (f r).val <;> rfl
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · exact Or.inr (Or.inl ⟨false,funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · exact Or.inr (Or.inl ⟨true,funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · have eq : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [eq]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · intro hc
    apply observe_proper b.prop
    rw [← e]
    cases flip
    · exact hc
    · exact inv_constant hc
  · intro p bank run hit
    apply hL p bank run
    rw [← e]
    cases flip
    · exact hit
    · exact avail_inv rfl hit

theorem lowProjected {R T E d L vs k}
    (hB : baseOK T R E = true) (sl : SliceN true R T (d,L,vs))
    (h : k < L + sumc d (R.map xN)) : LowN true R T (k+1) := by
  have root := baseOK_ok hB
  obtain ⟨⟨f,roots,dom,rest,nc,lo⟩,_⟩ := sl
  apply lowOf hB
  intro j hj live
  have run := list_run live (rootsW R) root.nodup rfl
  have supply' : supply true (roots.map observe)
      (((rootsW R).map observe).map (restrictRows f)) := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
    exact rest w hw
  have cost' : sumc d (R.map xN) ≤ mass (((rootsW R).map observe).map (restrictRows f)) := by
    simpa only [rootsW, RF, List.map_map, Function.comp_def] using sumc_ok dom (R.map xN)
  have bound := projected_bound f run nc Reach.start supply' lo
  change L + mass (((rootsW R).map observe).map (restrictRows f)) ≤ 0+j at bound
  omega

def w0 : Nat := 0x000000000a0a0a0a
def w1 : Nat := 0x000000000f0f0000
def w2 : Nat := 0x00000000a0a0a0a0
def w3 : Nat := 0x00000000aaaa0000
def w4 : Nat := 0x00000000aaaaaaaa
def w5 : Nat := 0x00000000f0f00000
def w6 : Nat := 0x00000000f0f0f0f0
def w7 : Nat := 0x00000000fcfcfcfc
def w8 : Nat := 0x00000000ffff0000
def w9 : Nat := 0x0000330000003300
def w10 : Nat := 0x0000aaaa0000aaaa
def w11 : Nat := 0x0000cccc0000cccc
def w12 : Nat := 0x0000ff000000ff00
def w13 : Nat := 0x00aaaaaa00aaaaaa
def w14 : Nat := 0x00f000f000f000f0
def w15 : Nat := 0x00ff000000ff0000
def w16 : Nat := 0x0a0a0000aaaa0000
def w17 : Nat := 0x0a0a0a0a0a0a0a0a
def w18 : Nat := 0x0a0a0a0aaaaaaaaa
def w19 : Nat := 0x0a0aaaaa0a0aaaaa
def w20 : Nat := 0x0c0c0c0c0c0c0c0c
def w21 : Nat := 0x0ccc0ccc0ccc0ccc
def w22 : Nat := 0x0f000f000f000f00
def w23 : Nat := 0x0f0f00000f0f0000
def w24 : Nat := 0x0f0f0000afaf0000
def w25 : Nat := 0x0f0f0000ffff0000
def w26 : Nat := 0x0f0f0f0f00000000
def w27 : Nat := 0x2222222222222222
def w28 : Nat := 0x22aa22aa22aa22aa
def w29 : Nat := 0x3030303030303030
def w30 : Nat := 0x3030f0f03030f0f0
def w31 : Nat := 0x3300330033003300
def w32 : Nat := 0x3333000033330000
def w33 : Nat := 0x3333333300000000
def w34 : Nat := 0x3333cccc3333cccc
def w35 : Nat := 0x4444444444444444
def w36 : Nat := 0x44cc44cc44cc44cc
def w37 : Nat := 0x50505050f0f0f0f0
def w38 : Nat := 0x5f5f00005f5f0000
def w39 : Nat := 0x5f5f5f5f00000000
def w40 : Nat := 0x7070707070707070
def w41 : Nat := 0x7700770077007700
def w42 : Nat := 0x8888000088880000
def w43 : Nat := 0x8888888888888888
def w44 : Nat := 0x8888aaaa8888aaaa
def w45 : Nat := 0x88aa88aa88aa88aa
def w46 : Nat := 0x8a8a8a8a8a8a8a8a
def w47 : Nat := 0xa0a00000a0a00000
def w48 : Nat := 0xa0a0a0a0a0a0a0a0
def w49 : Nat := 0xa0a0a0a0aaaaaaaa
def w50 : Nat := 0xa0a0aaaa0000aaaa
def w51 : Nat := 0xa0a0aaaaa0a0aaaa
def w52 : Nat := 0xaa00aa00aa00aa00
def w53 : Nat := 0xaaaa0000aaaa0000
def w54 : Nat := 0xaaaaaaaa00000000
def w55 : Nat := 0xaaaaaaaa0000aaaa
def w56 : Nat := 0xaaaaaaaa0a0a0a0a
def w57 : Nat := 0xaaaaaaaa88888888
def w58 : Nat := 0xaaaaaaaaa0a0a0a0
def w59 : Nat := 0xaaaaaaaaaaaaaaaa
def w60 : Nat := 0xb0b0b0b0b0b0b0b0
def w61 : Nat := 0xc0c0c0c0c0c0c0c0
def w62 : Nat := 0xc0c0c0c0f0f0f0f0
def w63 : Nat := 0xcc00cc00cc00cc00
def w64 : Nat := 0xcc00ff00cc00ff00
def w65 : Nat := 0xcccc0000cccc0000
def w66 : Nat := 0xcccc0000ffff0000
def w67 : Nat := 0xcccccccccccccccc
def w68 : Nat := 0xcfcf0000cfcf0000
def w69 : Nat := 0xd0d0d0d0d0d0d0d0
def w70 : Nat := 0xdd00dd00dd00dd00
def w71 : Nat := 0xeeeeeeeeeeeeeeee
def w72 : Nat := 0xf000f000f000f000
def w73 : Nat := 0xf000ff00f000ff00
def w74 : Nat := 0xf0f00000f0f00000
def w75 : Nat := 0xf0f03030f0f03030
def w76 : Nat := 0xf0f0f0f000000000
def w77 : Nat := 0xf0f0f0f00000f0f0
def w78 : Nat := 0xf0f0f0f050505050
def w79 : Nat := 0xf0f0f0f0c0c0c0c0
def w80 : Nat := 0xf0f0f0f0f0f0f0f0
def w81 : Nat := 0xf0f0f0f0fafafafa
def w82 : Nat := 0xf0f0f0f0fffff0f0
def w83 : Nat := 0xf0f0fcfcf0f0fcfc
def w84 : Nat := 0xf5f5000055550000
def w85 : Nat := 0xf5f50000f5f50000
def w86 : Nat := 0xf8f8f8f8f8f8f8f8
def w87 : Nat := 0xfafafafafafafafa
def w88 : Nat := 0xfcfc0000fcfc0000
def w89 : Nat := 0xfcfcf0f0cccc0000
def w90 : Nat := 0xfcfcfcfcfcfcfcfc
def w91 : Nat := 0xff000000ff000000
def w92 : Nat := 0xff003300ff003300
def w93 : Nat := 0xff005500ff005500
def w94 : Nat := 0xff00cc00ff00cc00
def w95 : Nat := 0xff00ff00ff00ff00
def w96 : Nat := 0xff00ffccff00ffcc
def w97 : Nat := 0xff0f0000ff0f0000
def w98 : Nat := 0xff0fff00ff0fff00
def w99 : Nat := 0xffccccccffcccccc
def w100 : Nat := 0xffccff00ffccff00
def w101 : Nat := 0xfff00000fff00000
def w102 : Nat := 0xfff0fff0fff0fff0
def w103 : Nat := 0xffff000000000000
def w104 : Nat := 0xffff000055550000
def w105 : Nat := 0xffff0000a0a00000
def w106 : Nat := 0xffff0000cccc0000
def w107 : Nat := 0xffff0000f0f00000
def w108 : Nat := 0xffff0000ffff0000
def w109 : Nat := 0xffff2222ffff2222
def w110 : Nat := 0xffff3300ffff3300
def w111 : Nat := 0xffff8888ffff8888
def w112 : Nat := 0xffffaa00ffffaa00
def w113 : Nat := 0xffffcc00ffffcc00
def w114 : Nat := 0xffffccccffffcccc
def w115 : Nat := 0xffffff00ffffff00
def w116 : Nat := 0xffffffff00000000
def w117 : Nat := 0xffffffff0a0a0a0a
def w118 : Nat := 0xffffffff0c0c0c0c
def w119 : Nat := 0xffffffff30303030
def w120 : Nat := 0xffffffff88888888
def w121 : Nat := 0xffffffffa0a0a0a0
def w122 : Nat := 0xffffffffcccc0000
def w123 : Nat := 0xffffffffcccccccc
def w124 : Nat := 0xfffffffff0f00000
def w125 : Nat := 0xfffffffff0f0f0f0
def s0_T : Nat := 0x7e7e7e7e7e7e7e7e
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := rfl
def s0_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_Y : ∀ q ∈ s0_Z, SliceN true s0_R s0_T q := by
  intro q h; cases h
def s0_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s0_t : Tabs := (0,10,s0_C.map (mkCut true s0_Z),(RN (RN (RN (RN (RL (2,0)) (RL (3,0))) (RL (4,0))) (RN (RL (3,7)) (RL (1,7)))) (RN (RN (RN (RL (1,0)) (RL (4,7))) (RL (6,7))) (RN (RL (5,7)) (RL (2,7))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_W : TabsP true s0_R s0_T s0_t := ⟨cutsGoodT s0_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s0_D1 : BTree StP := BL []
theorem s0_I1 : LevelNT true s0_T 1 s0_D1 := levelEmpty
noncomputable def s0_G2x0 : List StP := [([w43,w71,w80],[5,3,9]),([w59,w67,0xf2f2f2f2f2f2f2f2],[1,7,5,3]),([w59,w67,w69],[2,6,1,3,7]),([w59,w67,0xf4f4f4f4f4f4f4f4],[2,8,5,3]),([w59,w60,w67],[2,3,4,1,8]),([w48,w67,w87],[1,4,8]),([w59,0xcececececececece,w80],[1,4,5,7]),([w59,0xc4c4c4c4c4c4c4c4,w80],[2,6,4,1]),([w59,0xdcdcdcdcdcdcdcdc,w80],[2,10,1,3,7]),([0x8c8c8c8c8c8c8c8c,w59,w80],[2,4,1,3,8]),([w59,w61,w90],[2,6,7]),([0xaeaeaeaeaeaeaeae,w67,w80],[2,4,8,5,1]),([0xa2a2a2a2a2a2a2a2,w67,w80],[2,6,4,1]),([0xbabababababababa,w67,w80],[2,10,1,3,8]),([w46,w67,w80],[2,6,1,3,7])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_G2x0_ok : K true s0_T s0_t 1 s0_D1 s0_G2x0 = true := rfl
noncomputable def s0_D2 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s0_G2x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s0_I2 : LevelNT true s0_T 2 s0_D2 := (LN (LN (LN (LN (LN (LN (LL s0_B s0_W s0_I1 s0_G2x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s0_G3x0 : List StP := [([w43,w59,w67,w80],[5,3,6,4,1,2,0]),([w59,w67,w71,w80],[5,3,6,4,2,1,0]),([w27,w59,w67,w80],[3,5,2,4,1,6,9,0]),([w35,w59,w67,w80],[3,5,6,1,2,4,9,0]),([w48,w59,w67,w80],[1,4,6,3,5,2,0]),([w59,w67,w80,w87],[1,4,6,3,2,5,0]),([w17,w59,w67,w80],[1,4,2,3,5,6,8,0]),([0x5050505050505050,w59,w67,w80],[1,4,6,5,2,3,8,0]),([w59,w61,w67,w80],[2,6,4,3,5,1,0]),([w59,w67,w80,w90],[2,6,4,3,1,5,0]),([w20,w59,w67,w80],[2,6,1,3,4,5,7,0]),([w29,w59,w67,w80],[2,6,4,5,1,3,7,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_G3x0_ok : K true s0_T s0_t 2 s0_D2 s0_G3x0 = true := rfl
noncomputable def s0_D3 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s0_G3x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s0_I3 : LevelNT true s0_T 3 s0_D3 := (LN (LN (LN (LN (LN (LN (LL s0_B s0_W s0_I2 s0_G3x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s0_G4x0 : List StP := [([w59,w67,w80],[2,6,1,4,5,3,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_G4x0_ok : K true s0_T s0_t 3 s0_D3 s0_G4x0 = true := rfl
noncomputable def s0_D4 : BTree StP := (BL s0_G4x0)
theorem s0_I4 : LevelNT true s0_T 4 s0_D4 := (LL s0_B s0_W s0_I3 s0_G4x0_ok)
theorem s0_L : LowN true s0_R s0_T 5 := lowSearchT s0_B s0_I4 0 rfl
def s1_T : Nat := 0x7eee7eee7eee7eee
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_slice : SliceN true s1_R s1_T (0x000000000000f0f0,5,[0,1,3]) := mkSlice (w := 4) s1_B s0_B s0_L rfl
theorem s1_L : LowN true s1_R s1_T 6 := lowProjected (k := 5) s1_B s1_slice (by decide)
def s2_T : Nat := 0x2afcfcfc2afcfcfc
def s2_R : List Nat := [0,1,2,3,4]
def s2_E : List (Nat × Nat × Nat) := [(0,24,25),(1,0,2),(2,0,4),(3,17,25),(4,9,25)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_slice : SliceN true s2_R s2_T (0x00000000aaaaaaaa,6,[1,2,3,4]) := mkSlice (w := 1) s2_B s1_B s1_L rfl
theorem s2_L : LowN true s2_R s2_T 7 := lowProjected (k := 6) s2_B s2_slice (by decide)
def s3_T : Nat := 0x2afc2afc2afc2afc
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_slice : SliceN true s3_R s3_T (0x000000000000aaaa,5,[1,2,3]) := mkSlice (w := 1) s3_B s0_B s0_L rfl
theorem s3_L : LowN true s3_R s3_T 6 := lowProjected (k := 5) s3_B s3_slice (by decide)
def s4_T : Nat := 0x1bba1bba1bba1bba
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_slice : SliceN true s4_R s4_T (0x0000000000003333,5,[0,2,3]) := mkSlice (w := 0) s4_B s0_B s0_L rfl
theorem s4_L : LowN true s4_R s4_T 6 := lowProjected (k := 5) s4_B s4_slice (by decide)
def s5_T : Nat := 0x2e2e2e2e2e2e2e2e
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_Y : ∀ q ∈ s5_Z, SliceN true s5_R s5_T q := by
  intro q h; cases h
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s5_t : Tabs := (0,6,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RL (1,0)) (RL (2,6))) (RL (1,7))) (RN (RN (RL (1,4)) (RL (5,6))) (RL (2,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s5_D1 : BTree StP := BL []
theorem s5_I1 : LevelNT true s5_T 1 s5_D1 := levelEmpty
noncomputable def s5_G2x0 : List StP := [([w59,w67,w80],[1,4,5,6,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_G2x0_ok : K true s5_T s5_t 1 s5_D1 s5_G2x0 = true := rfl
noncomputable def s5_D2 : BTree StP := (BL s5_G2x0)
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := (LL s5_B s5_W s5_I1 s5_G2x0_ok)
theorem s5_L : LowN true s5_R s5_T 3 := lowSearchT s5_B s5_I2 0 rfl
def s6_T : Nat := 0x002e002e002e002e
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_slice : SliceN true s6_R s6_T (0x00000000000000ff,3,[0,1,2]) := mkSlice (w := 0) s6_B s5_B s5_L rfl
theorem s6_L : LowN true s6_R s6_T 4 := lowProjected (k := 3) s6_B s6_slice (by decide)
def s7_T : Nat := 0x02ee02ee02ee02ee
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_slice : SliceN true s7_R s7_T (0x0000000000000f0f,3,[0,1,3]) := mkSlice (w := 0) s7_B s5_B s5_L rfl
theorem s7_L : LowN true s7_R s7_T 4 := lowProjected (k := 3) s7_B s7_slice (by decide)
def s8_T : Nat := 0x6666666666666666
def s8_R : List Nat := [0,1]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s8_Y : ∀ q ∈ s8_Z, SliceN true s8_R s8_T q := by
  intro q h; cases h
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s8_t : Tabs := (0,4,s8_C.map (mkCut true s8_Z),(RN (RN (RL (1,0)) (RL (2,0))) (RN (RL (1,3)) (RL (2,3)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s8_D1 : BTree StP := BL []
theorem s8_I1 : LevelNT true s8_T 1 s8_D1 := levelEmpty
noncomputable def s8_G2x0 : List StP := [([w59,w67],[1,4,3,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s8_G2x0_ok : K true s8_T s8_t 1 s8_D1 s8_G2x0 = true := rfl
noncomputable def s8_D2 : BTree StP := (BL s8_G2x0)
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := (LL s8_B s8_W s8_I1 s8_G2x0_ok)
theorem s8_L : LowN true s8_R s8_T 3 := lowSearchT s8_B s8_I2 0 rfl
def s9_T : Nat := 0xbebebebebebebebe
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_slice : SliceN true s9_R s9_T (0x0000000000000055,3,[1,2]) := mkSlice (w := 0) s9_B s8_B s8_L rfl
theorem s9_L : LowN true s9_R s9_T 4 := lowProjected (k := 3) s9_B s9_slice (by decide)
def s10_T : Nat := 0x9898989898989898
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_slice : SliceN true s10_R s10_T (0x00000000000000f0,3,[0,1]) := phaseSlice (w := 4) (flip := true) s8_B s8_L rfl
theorem s10_L : LowN true s10_R s10_T 4 := lowProjected (k := 3) s10_B s10_slice (by decide)
def s11_T : Nat := 0x0898089808980898
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0x000000000000f0f0,4,[3,0,1]),(0x00000000000000ff,4,[0,1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_Y : ∀ q ∈ s11_Z, SliceN true s11_R s11_T q := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨phaseSlice (w := 4) (flip := true) s9_B s9_L rfl,mkSlice (w := 0) s11_B s10_B s10_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s11_t : Tabs := (2,19,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RN (RN (RL (4,0)) (RL (11,2))) (RL (3,15))) (RN (RL (3,1)) (RL (3,5)))) (RN (RN (RN (RL (4,6)) (RL (11,10))) (RL (3,9))) (RN (RL (7,15)) (RL (4,8))))) (RN (RN (RN (RN (RL (4,5)) (RL (11,9))) (RL (3,0))) (RN (RL (3,2)) (RL (3,6)))) (RN (RN (RL (4,12)) (RL (3,10))) (RN (RL (11,15)) (RL (11,1)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s11_D2 : BTree StP := BL []
theorem s11_I2 : LevelNT true s11_T 2 s11_D2 := levelEmpty
noncomputable def s11_G3x0 : List StP := [([w43,w71,w80,w95],[1,8,4,7,10]),([w59,w67,w69,w95],[3,6,1,4,5,14,12,11,9]),([w59,w67,w80,0xff22ff22ff22ff22],[3,16,6,1,14,12,2,15,9]),([w59,w60,w67,w95],[6,1,4,2,5,12,13,9,11]),([w59,w67,w80,0xff44ff44ff44ff44],[2,17,5,1,13,11,3,15,9])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G3x0_ok : K true s11_T s11_t 2 s11_D2 s11_G3x0 = true := rfl
noncomputable def s11_D3 : BTree StP := (BL s11_G3x0)
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := (LL s11_B s11_W s11_I2 s11_G3x0_ok)
noncomputable def s11_G4x0 : List StP := [([w43,w59,w67,w80,w95],[1,8,4,7,6,5,3,2,0]),([w59,w67,w71,w80,w95],[1,8,4,7,6,5,2,3,0]),([w27,w59,w67,w80,w95],[1,4,8,7,2,5,3,6,10,20,21,0]),([w35,w59,w67,w80,w95],[1,4,8,7,6,3,2,5,10,20,21,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G4x0_ok : K true s11_T s11_t 3 s11_D3 s11_G4x0 = true := rfl
noncomputable def s11_D4 : BTree StP := (BL s11_G4x0)
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := (LL s11_B s11_W s11_I3 s11_G4x0_ok)
noncomputable def s11_G5x0 : List StP := [([w59,w67,w80,w95],[2,19,3,18,1,8,4,7,21,20,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G5x0_ok : K true s11_T s11_t 4 s11_D4 s11_G5x0 = true := rfl
noncomputable def s11_D5 : BTree StP := (BL s11_G5x0)
theorem s11_I5 : LevelNT true s11_T 5 s11_D5 := (LL s11_B s11_W s11_I4 s11_G5x0_ok)
theorem s11_L : LowN true s11_R s11_T 6 := lowSearchT s11_B s11_I5 0 rfl
def s12_T : Nat := 0x2c2c2c2c2c2c2c2c
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_slice : SliceN true s12_R s12_T (0x00000000000000aa,3,[1,2]) := mkSlice (w := 1) s12_B s8_B s8_L rfl
theorem s12_L : LowN true s12_R s12_T 4 := lowProjected (k := 3) s12_B s12_slice (by decide)
def s13_T : Nat := 0xacacacacacacacac
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_Y : ∀ q ∈ s13_Z, SliceN true s13_R s13_T q := by
  intro q h; cases h
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s13_t : Tabs := (0,5,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RL (2,0)) (RL (5,1))) (RL (2,6))) (RN (RL (2,1)) (RL (3,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s13_D1 : BTree StP := BL []
theorem s13_I1 : LevelNT true s13_T 1 s13_D1 := levelEmpty
noncomputable def s13_G2x0 : List StP := [([w59,w67,w80],[1,3,5,2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G2x0_ok : K true s13_T s13_t 1 s13_D1 s13_G2x0 = true := rfl
noncomputable def s13_D2 : BTree StP := (BL s13_G2x0)
theorem s13_I2 : LevelNT true s13_T 2 s13_D2 := (LL s13_B s13_W s13_I1 s13_G2x0_ok)
theorem s13_L : LowN true s13_R s13_T 3 := lowSearchT s13_B s13_I2 0 rfl
def s14_T : Nat := 0xacf8acf8acf8acf8
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0x0000000000005555,4,[1,2,3]),(0x000000000000cccc,4,[0,2,3]),(0x000000000000ff00,3,[0,1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_Y : ∀ q ∈ s14_Z, SliceN true s14_R s14_T q := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s14_B s12_B s12_L rfl,mkSlice (w := 2) s14_B s9_B s9_L rfl,mkSlice (w := 8) s14_B s13_B s13_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (0,[(2,0,1)]))) (RN (RL (1,[])) (RL (2,[]))))
def s14_t : Tabs := (4,15,s14_C.map (mkCut true s14_Z),(RN (RN (RN (RN (RL (3,1)) (RL (10,14))) (RN (RL (4,2)) (RL (3,8)))) (RN (RN (RL (4,0)) (RL (5,12))) (RN (RL (10,8)) (RL (13,9))))) (RN (RN (RN (RL (3,2)) (RL (4,1))) (RN (RL (10,2)) (RL (4,8)))) (RN (RN (RL (4,12)) (RL (13,1))) (RL (13,12))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s14_D2 : BTree StP := BL []
theorem s14_I2 : LevelNT true s14_T 2 s14_D2 := levelEmpty
noncomputable def s14_G3x0 : List StP := [([w21,w59,w80,w95],[7,3,1,2,4,5,10,11,6]),([0xafaaafaaafaaafaa,w67,w80,w95],[8,2,1,3,4,5,13,12])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G3x0_ok : K true s14_T s14_t 2 s14_D2 s14_G3x0 = true := rfl
noncomputable def s14_D3 : BTree StP := (BL s14_G3x0)
theorem s14_I3 : LevelNT true s14_T 3 s14_D3 := (LL s14_B s14_W s14_I2 s14_G3x0_ok)
noncomputable def s14_G4x0 : List StP := [([w20,w59,w80,w95],[8,2,4,6,7,1,3,15,5,17,18]),([w59,w67,w72,w80,w95],[7,2,8,1,3,5,9,4,14,6,17,0]),([w22,w59,w67,w80,w95],[2,1,7,3,4,9,6,10,11,5,12,16,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G4x0_ok : K true s14_T s14_t 3 s14_D3 s14_G4x0 = true := rfl
noncomputable def s14_D4 : BTree StP := (BL s14_G4x0)
theorem s14_I4 : LevelNT true s14_T 4 s14_D4 := (LL s14_B s14_W s14_I3 s14_G4x0_ok)
noncomputable def s14_G5x0 : List StP := [([w59,w67,w80,w95],[7,8,2,3,4,6,9,1,17,16,19,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G5x0_ok : K true s14_T s14_t 4 s14_D4 s14_G5x0 = true := rfl
noncomputable def s14_D5 : BTree StP := (BL s14_G5x0)
theorem s14_I5 : LevelNT true s14_T 5 s14_D5 := (LL s14_B s14_W s14_I4 s14_G5x0_ok)
theorem s14_L : LowN true s14_R s14_T 6 := lowSearchT s14_B s14_I5 0 rfl
def s15_T : Nat := 0x88b888b888b888b8
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_slice : SliceN true s15_R s15_T (0x00000000000000ff,3,[0,2,1]) := mkSlice (w := 0) s15_B s13_B s13_L rfl
theorem s15_L : LowN true s15_R s15_T 4 := lowProjected (k := 3) s15_B s15_slice (by decide)
def s16_T : Nat := 0xacfcacfcacfcacfc
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_slice : SliceN true s16_R s16_T (0x0000000000005555,3,[1,2,3]) := mkSlice (w := 0) s16_B s5_B s5_L rfl
theorem s16_L : LowN true s16_R s16_T 4 := lowProjected (k := 3) s16_B s16_slice (by decide)
def s17_T : Nat := 0x98b898b898b898b8
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_slice : SliceN true s17_R s17_T (0x000000000000f0f0,4,[3,1,0]) := phaseSlice (w := 4) (flip := true) s12_B s12_L rfl
theorem s17_L : LowN true s17_R s17_T 5 := lowProjected (k := 4) s17_B s17_slice (by decide)
def s18_T : Nat := 0x038b9b88038b9b88
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,0,8),(4,0,16)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0x000000000f0f0f0f,6,[0,3,4,1]),(0x00000000aaaaaaaa,6,[1,2,3,4]),(0x0000000055555555,4,[3,4,2,1]),(0x0000000033333333,4,[3,4,0,2]),(0x00000000f0f0f0f0,6,[0,1,3,4]),(0x00000000ff00ff00,6,[4,2,1,0]),(0x000000000000f0f0,4,[0,1,3]),(0x000000000a0a0a0a,5,[1,3,4]),(0x0000000000ff00ff,4,[0,1,4,2]),(0x00000000ffff0000,4,[3,2,1,0]),(0x000000000000ffff,5,[0,1,3,2]),(0x0000000000ff0000,3,[2,1,0]),(0x0000000011111111,3,[3,4,2]),(0x000000000000ff00,4,[2,1,0]),(0x00000000aaaa0000,3,[3,2,1]),(0x00000000000f000f,3,[0,4,1]),(0x00000000f000f000,4,[4,0,1])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_Y : ∀ q ∈ s18_Z, SliceN true s18_R s18_T q := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s18_B s3_B s3_L rfl,mkSlice (w := 1) s18_B s4_B s4_L rfl,mkSlice (w := 0) s18_B s6_B s6_L rfl,mkSlice (w := 0) s18_B s7_B s7_L rfl,mkSlice (w := 4) s18_B s11_B s11_L rfl,phaseSlice (w := 8) (flip := true) s14_B s14_L rfl,mkSlice (w := 4) s18_B s10_B s10_L rfl,mkSlice (w := 1) s18_B s0_B s0_L rfl,mkSlice (w := 0) s18_B s15_B s15_L rfl,phaseSlice (w := 16) (flip := true) s16_B s16_L rfl,mkSlice (w := 0) s18_B s17_B s17_L rfl,phaseSlice (w := 16) (flip := true) s5_B s5_L rfl,mkSlice (w := 0) s18_B s5_B s5_L rfl,phaseSlice (w := 8) (flip := true) s12_B s12_L rfl,phaseSlice (w := 17) (flip := true) s13_B s13_L rfl,mkSlice (w := 0) s18_B s13_B s13_L rfl,phaseSlice (w := 12) (flip := true) s9_B s9_L rfl,by simp⟩
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (0,[(2,2,3),(1,4,0)]))) (RN (RL (5,[(3,0,3)])) (RL (5,[(2,0,2)])))) (RN (RN (RL (10,[])) (RL (4,[(2,1,3)]))) (RL (0,[(2,1,2)])))) (RN (RN (RN (RL (5,[(0,2,3),(1,4,1)])) (RL (7,[(0,1,2)]))) (RN (RL (4,[(3,1,3),(3,4,2)])) (RL (5,[(3,0,2),(3,4,1)])))) (RN (RN (RL (7,[(1,0,2)])) (RL (7,[(0,0,2)]))) (RL (5,[(3,2,3),(1,4,0)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (14,[]))) (RN (RL (4,[(3,1,2)])) (RL (0,[(1,0,3)])))) (RN (RN (RL (0,[(1,1,3)])) (RL (10,[(3,1,3)]))) (RL (5,[(3,2,3)])))) (RN (RN (RN (RL (8,[])) (RL (4,[(2,1,3),(3,4,2)]))) (RL (0,[(0,1,2)]))) (RN (RN (RL (1,[(2,0,3)])) (RL (4,[(3,1,3),(3,4,0)]))) (RL (10,[(1,1,2)])))))) (RN (RN (RN (RN (RN (RL (0,[(0,0,3)])) (RL (1,[(2,2,3)]))) (RN (RL (5,[(1,1,2)])) (RL (5,[(0,0,2),(3,4,3)])))) (RN (RN (RL (5,[])) (RL (13,[(1,0,1)]))) (RL (1,[(3,0,2),(1,4,3)])))) (RN (RN (RN (RL (4,[(0,0,1)])) (RL (4,[(0,1,2)]))) (RN (RL (4,[(3,1,3)])) (RL (1,[(3,0,3),(3,4,2)])))) (RN (RN (RL (11,[])) (RL (13,[(2,0,1)]))) (RL (5,[(1,2,3)]))))) (RN (RN (RN (RN (RL (4,[])) (RL (1,[(0,2,3)]))) (RN (RL (4,[(1,1,3)])) (RL (4,[(2,1,3),(1,4,2)])))) (RN (RN (RL (1,[(1,0,2)])) (RL (4,[(0,1,3)]))) (RL (0,[(0,2,3)])))) (RN (RN (RN (RL (1,[(2,0,2)])) (RL (5,[(1,1,2),(1,0,2)]))) (RL (13,[]))) (RN (RN (RL (7,[(3,0,2)])) (RL (5,[(1,0,2)]))) (RL (1,[(1,2,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (0,[(2,0,3)])) (RL (0,[(2,2,3),(1,4,1)]))) (RN (RL (1,[(3,0,1)])) (RL (10,[(3,1,2)])))) (RN (RN (RL (5,[(0,2,3)])) (RL (5,[(1,1,2),(3,0,2)]))) (RL (4,[(2,0,1)])))) (RN (RN (RN (RL (6,[])) (RL (0,[(1,1,3),(2,4,0)]))) (RN (RL (0,[(2,2,3),(3,4,1)])) (RL (1,[(2,0,3),(3,4,2)])))) (RN (RN (RL (0,[(2,2,3)])) (RL (0,[(3,2,3)]))) (RL (1,[(0,0,3)]))))) (RN (RN (RN (RN (RL (3,[])) (RL (4,[(2,0,3)]))) (RN (RL (0,[(2,1,3)])) (RL (16,[])))) (RN (RN (RL (7,[(3,0,1)])) (RL (15,[]))) (RL (7,[(0,0,1)])))) (RN (RN (RN (RL (1,[(0,0,2)])) (RL (6,[(3,1,2)]))) (RL (0,[(0,1,2),(1,4,0)]))) (RN (RN (RL (7,[(3,0,2),(3,3,1)])) (RL (5,[(3,0,3),(2,1,2)]))) (RL (4,[(0,0,2)])))))) (RN (RN (RN (RN (RN (RL (1,[])) (RL (7,[(2,1,2)]))) (RN (RL (10,[(1,1,3)])) (RL (9,[(3,0,3)])))) (RN (RN (RL (1,[(3,0,2)])) (RL (0,[(0,1,3)]))) (RL (7,[(3,0,1),(1,3,2)])))) (RN (RN (RN (RL (7,[])) (RL (5,[(2,1,2)]))) (RL (4,[(0,2,3)]))) (RN (RN (RL (1,[(3,0,3)])) (RL (0,[(3,1,3),(1,4,2)]))) (RL (5,[(2,2,3)]))))) (RN (RN (RN (RN (RL (1,[(1,0,1)])) (RL (4,[(0,2,3),(3,4,0)]))) (RN (RL (0,[(1,2,3)])) (RL (0,[(3,2,3),(1,4,1)])))) (RN (RN (RL (1,[(1,0,3)])) (RL (0,[(3,2,3),(3,4,1)]))) (RL (7,[(2,0,2)])))) (RN (RN (RN (RL (9,[])) (RL (4,[(0,2,3),(1,4,1)]))) (RL (4,[(2,2,3)]))) (RN (RN (RL (12,[])) (RL (5,[(3,0,2)]))) (RL (7,[(1,1,2)]))))))))
def s18_t : Tabs := (107,83,s18_C.map (mkCut true s18_Z),(RN (RN (RN (RN (RN (RN (RN (RL (9,13)) (RL (23,6))) (RL (25,27))) (RN (RN (RL (12,10)) (RL (23,20))) (RL (24,10)))) (RN (RN (RN (RL (16,18)) (RL (11,29))) (RL (7,6))) (RN (RL (19,21)) (RL (3,13))))) (RN (RN (RN (RN (RL (8,0)) (RL (7,2))) (RL (11,13))) (RN (RL (24,26)) (RL (11,5)))) (RN (RN (RN (RL (3,1)) (RL (16,5))) (RL (11,1))) (RN (RL (3,0)) (RL (15,27)))))) (RN (RN (RN (RN (RN (RL (12,13)) (RL (24,0))) (RL (9,10))) (RN (RN (RL (7,5)) (RL (24,27))) (RL (8,13)))) (RN (RN (RN (RL (16,0)) (RL (12,30))) (RL (7,13))) (RN (RL (7,21)) (RL (9,28))))) (RN (RN (RN (RN (RL (11,27)) (RL (9,27))) (RL (15,31))) (RN (RL (3,27)) (RL (16,4)))) (RN (RN (RN (RL (17,1)) (RL (19,22))) (RL (17,21))) (RN (RL (3,18)) (RL (17,18))))))) (RN (RN (RN (RN (RN (RN (RL (16,20)) (RL (23,27))) (RL (3,6))) (RN (RN (RL (9,1)) (RL (23,22))) (RL (7,31)))) (RN (RN (RN (RL (19,18)) (RL (12,29))) (RL (3,10))) (RN (RL (8,26)) (RL (8,2))))) (RN (RN (RN (RN (RL (3,2)) (RL (8,1))) (RL (12,0))) (RN (RL (23,21)) (RL (12,26)))) (RN (RN (RN (RL (12,4)) (RL (17,27))) (RL (12,14))) (RN (RL (15,13)) (RL (16,1)))))) (RN (RN (RN (RN (RN (RL (19,27)) (RL (3,4))) (RL (12,20))) (RN (RL (11,10)) (RL (11,2)))) (RN (RN (RN (RL (8,10)) (RL (15,29))) (RL (9,0))) (RN (RL (16,2)) (RL (11,31))))) (RN (RN (RN (RN (RL (12,28)) (RL (11,26))) (RL (19,2))) (RN (RL (24,28)) (RL (23,31)))) (RN (RN (RN (RL (3,5)) (RL (19,31))) (RL (16,26))) (RN (RL (3,21)) (RL (19,1)))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s18_D3 : BTree StP := BL []
theorem s18_I3 : LevelNT true s18_T 3 s18_D3 := levelEmpty
noncomputable def s18_G4x0 : List StP := [([w59,w67,0xfcfca800fcfca800,w95,w108],[12,6,1,5,11,7,13,2,42,37]),([w34,w59,0xcc003300cc003300,w67,w80],[3,6,26,27,1,23,55,11,5,38])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G4x0_ok : K true s18_T s18_t 3 s18_D3 s18_G4x0 = true := rfl
noncomputable def s18_D4 : BTree StP := (BL s18_G4x0)
theorem s18_I4 : LevelNT true s18_T 4 s18_D4 := (LL s18_B s18_W s18_I3 s18_G4x0_ok)
noncomputable def s18_G5x0 : List StP := [([w43,w67,w70,w80,w95,w108],[8,24,6,12,9,11,20,2,29,34,31,17,5]),([w41,w59,w67,w86,w95,w108],[34,16,2,1,12,7,3,8,11,5]),([w41,w59,w67,w90,w95,w108],[6,7,11,3,2,1,16,17,8,5,13]),([w31,w43,w59,w90,w95,w108],[7,11,3,1,9,4,17,37,54,6,13,115,91]),([w59,w67,w70,w90,w95,w108],[6,8,17,2,16,11,20,24,1,31,13,32,5]),([w27,w31,w59,w90,w95,w108],[1,9,15,8,16,6,4,17,3,53,5,52,91]),([w34,w59,w67,w80,w95],[3,6,8,26,27,1,5,2,7,4,11,14,89,130,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G5x0_ok : K true s18_T s18_t 4 s18_D4 s18_G5x0 = true := rfl
noncomputable def s18_G5x1 : List StP := [([w43,w67,w80,w95,w108,w112],[5,1,4,6,12,10,9,29,34,17,38,61,59,51,8,86]),([w43,w67,w80,w93,w95,w108],[8,24,6,12,9,11,2,29,34,20,3,44,31,17,5,116]),([w59,w67,w90,w95,w108,w112],[6,5,4,17,2,25,10,1,13,8,90,0]),([w59,w67,w90,w93,w95,w108],[6,8,17,2,16,11,24,1,20,18,44,31,13,32,5,155]),([w13,w29,w67,w95,w108],[3,8,12,10,5,2,1,9,16,169,115,177]),([w13,w31,w67,w80,w108],[10,3,2,8,9,1,15,5,18,13,43,161,116,169,110]),([w32,w59,w67,w80,w92],[6,1,23,2,26,19,8,15,3,5,50,27,181,89])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G5x1_ok : K true s18_T s18_t 4 s18_D4 s18_G5x1 = true := rfl
noncomputable def s18_G5x2 : List StP := [([w12,w43,w52,w67,w80,w108],[3,4,1,6,9,12,5,11,42,38,7,29,34,31,17,55]),([w32,w59,w67,w80,w95,w109],[6,1,5,12,2,64,7,15,9,8,42,3,17,60,23,88,140]),([w12,w36,w59,w67,w80,w108],[6,1,3,11,5,4,30,78,38,7,13,80,31,55,144]),([w12,w52,w59,w67,w90,w108],[5,11,6,4,37,2,1,16,42,7,20,23,17,31,13,32,91]),([w12,w59,w63,w67,w90,w108],[6,5,11,4,16,2,1,20,57,7,3,31,37,23,13,32,124,159]),([w12,w28,w59,w67,w80,w108],[13,2,1,12,11,5,18,15,7,6,16,27])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G5x2_ok : K true s18_T s18_t 4 s18_D4 s18_G5x2 = true := rfl
noncomputable def s18_G5x3 : List StP := [([w59,w67,w83,w92,w108],[3,10,9,2,5,8,16,1,4,15,21,14,89])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G5x3_ok : K true s18_T s18_t 4 s18_D4 s18_G5x3 = true := rfl
noncomputable def s18_G5x4 : List StP := [([w59,w67,w80,w95,0xffff44ccffff44cc],[3,6,28,30,2,5,50,8,1,7,11,89]),([0x3333220033332200,w59,w67,w80,w95,w108],[6,1,5,7,12,13,3,30,18,8,69,42,40,16,26,38,61,23,148,90,149,134]),([w59,w67,w80,w92,w114],[3,6,2,5,50,1,28,8,15,27,21,13,89,181]),([w59,w67,w75,w96,w108],[58,22,3,10,2,5,8,1,4,23,14,11,186,187])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G5x4_ok : K true s18_T s18_t 4 s18_D4 s18_G5x4 = true := rfl
noncomputable def s18_G5x5 : List StP := [([w43,w67,w80,w95,w108,w109],[5,1,4,6,12,10,9,29,34,17,38,77,59,51,7,86]),([w59,w67,w86,w95,w108,w111],[12,3,2,5,4,79,1,9,17,8]),([w59,w67,w90,w95,w108,w111],[10,5,4,3,2,1,17,25,12,8]),([w59,w67,w80,w95,0xffff2200ffff2200],[8,14,12,2,6,4,7,1,19,71,11,135,115,99]),([w59,w67,w90,w95,w108,w109],[6,5,4,17,2,25,10,1,12,7,138,91]),([w9,w59,w67,w90,w95,w108],[6,2,1,3,11,16,4,37,5,8,31,13,53,32,23]),([w29,w59,w67,w95,w99,w108],[6,5,11,3,7,1,4,24,38,13,163])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G5x5_ok : K true s18_T s18_t 4 s18_D4 s18_G5x5 = true := rfl
noncomputable def s18_G5x6 : List StP := [([w43,w59,w64,w67,w80,w108],[5,1,4,11,7,2,12,6,13,35,3,17,124,125]),([w27,w59,w64,w67,w80,w108],[5,2,7,1,15,18,12,6,3,13,29,11,9,17]),([w59,w67,w90,w92,w108],[4,1,15,2,3,5,16,8,10,25,13,115,160,165]),([w29,w59,w67,w92,w108],[6,5,11,3,4,2,1,9,13,8,15,14,10,21,16,89,171]),([w59,w67,w80,w92,w108],[3,10,9,2,5,8,1,19,4,15,21,14,89])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G5x6_ok : K true s18_T s18_t 4 s18_D4 s18_G5x6 = true := rfl
noncomputable def s18_G5x7 : List StP := [([w59,w67,w80,w95,0xff888888ff888888,w108],[12,3,2,5,11,4,7,24,21,1,35,6,17,129]),([w59,w67,w90,w95,w108,w110],[3,4,2,16,6,25,1,10,13,53,36,8,5,7,160,138]),([w29,w59,w67,w95,w108,w110],[6,4,3,8,1,13,9,2,16,10,45,36,5,7,171,170]),([w29,w59,w67,w91,w95,w114],[6,3,1,5,24,28,21,32,38,72,13,23,8,36,11,115])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G5x7_ok : K true s18_T s18_t 4 s18_D4 s18_G5x7 = true := rfl
noncomputable def s18_G5x8 : List StP := [([0x8800ff008800ff00,w43,w59,w67,w80,w108],[5,1,4,11,7,2,12,6,17,113,93]),([w59,w67,w80,w95,0xff222222ff222222,w108],[12,6,5,11,2,1,21,18,15,29,3,17,9,36,129]),([w59,0xbb003300bb003300,w67,w80,w108],[6,5,9,2,8,3,15,19,1,4,10,33,14,89]),([w12,w59,w67,w90,w95,w114],[6,3,2,1,32,11,7,23,73,5,28,16,67,162]),([w59,w67,0xfcfc3030fcfc3030,w95,w108],[12,25,3,2,5,4,8,1,15,6,10,89]),([w59,w67,w90,w92,w95,w108],[3,8,6,2,1,16,11,31,13,32,5,165]),([w12,w29,w59,w67,w95,w114],[6,3,7,23,1,2,28,11,49,5,32,48,13,67,175]),([w29,w44,w67,w95,w108],[6,5,7,3,8,4,2,1,12,13,14,10,9,11,16,176])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G5x8_ok : K true s18_T s18_t 4 s18_D4 s18_G5x8 = true := rfl
noncomputable def s18_G5x9 : List StP := [([w59,w67,w80,w95,0xffccddccffccddcc,w108],[6,8,4,2,18,7,24,12,11,83,34,44,3,17,13,157]),([w13,w67,w80,w95,w114],[1,18,15,28,2,8,3,6,27,49,14,13,115,183,93]),([w59,w67,w75,w92,w108],[3,10,9,2,5,8,1,4,15,13,22,21,14,89])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G5x9_ok : K true s18_T s18_t 4 s18_D4 s18_G5x9 = true := rfl
noncomputable def s18_G5x10 : List StP := [([w59,w67,w80,0xff007700ff007700,w108],[12,3,10,2,5,8,1,19,15,4,9,14,89]),([w43,w59,w90,w95,w108,w114],[5,4,7,9,1,3,6,33,16,115,91]),([w27,w59,w90,w95,w108,w114],[9,1,5,4,25,6,7,17,3,18,32,40,68,54,91]),([w59,w67,w90,w95,w108,w113],[3,5,4,10,2,1,16,25,13,8]),([w59,w67,w90,w94,w95,w108],[3,11,7,2,16,24,6,20,51,13,37,57,5,4,163]),([w29,w59,w67,w95,w108,w113],[6,5,4,1,2,13,9,10,16,8]),([w29,w59,w64,w67,w108],[6,5,7,3,11,2,1,4,12,13,14,10,9,16,125,124]),([w34,w59,w67,w80,w95,w114],[3,6,1,5,2,4,7,27,9,8,28,26,110])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G5x10_ok : K true s18_T s18_t 4 s18_D4 s18_G5x10 = true := rfl
noncomputable def s18_D5 : BTree StP := (BN (BN (BN (BN (BN (BL s18_G5x0) (BL s18_G5x1)) (BL s18_G5x2)) (BL s18_G5x3)) (BL s18_G5x4)) (BN (BN (BL []) (BN (BL s18_G5x5) (BL s18_G5x6))) (BN (BL []) (BN (BN (BL s18_G5x7) (BL s18_G5x8)) (BN (BL s18_G5x9) (BL s18_G5x10))))))
theorem s18_I5 : LevelNT true s18_T 5 s18_D5 := (LN (LN (LN (LN (LN (LL s18_B s18_W s18_I4 s18_G5x0_ok) (LL s18_B s18_W s18_I4 s18_G5x1_ok)) (LL s18_B s18_W s18_I4 s18_G5x2_ok)) (LL s18_B s18_W s18_I4 s18_G5x3_ok)) (LL s18_B s18_W s18_I4 s18_G5x4_ok)) (LN (LN levelEmpty (LN (LL s18_B s18_W s18_I4 s18_G5x5_ok) (LL s18_B s18_W s18_I4 s18_G5x6_ok))) (LN levelEmpty (LN (LN (LL s18_B s18_W s18_I4 s18_G5x7_ok) (LL s18_B s18_W s18_I4 s18_G5x8_ok)) (LN (LL s18_B s18_W s18_I4 s18_G5x9_ok) (LL s18_B s18_W s18_I4 s18_G5x10_ok))))))
noncomputable def s18_G6x0 : List StP := [([w27,w43,w67,w80,w95,w108],[2,5,7,15,1,4,3,6,12,9,46,41,14,8,18,20,10,88,87,89,86,0]),([w43,w59,w67,w86,w95,w108],[5,4,8,2,7,12,3,1,11,9,34,89,91,88,86,92,93,0]),([0x8800880088008800,w59,w67,w80,w95,w108],[1,8,7,5,12,3,10,19,2,9,20,30,4,18,14,96,89,90,84,97,99,100,101]),([w41,w59,w67,w80,w95,w108],[8,12,1,3,7,10,4,9,2,5,16,105,96,101,99,100,0]),([w41,w43,w59,w67,w80,w95,w108],[2,7,8,4,3,9,1,12,6,17,11,88,105,106,0]),([w43,w52,w67,w80,w95,w108],[7,1,6,12,2,5,3,9,11,41,8,46,14,29,10,35,44,115,101,86,0]),([w10,w43,w67,w80,w95,w108],[4,1,3,2,10,12,14,8,11,9,82,46,35,18,7,13,40,115,100,86,87,116,0]),([w43,w59,w67,w90,w95,w108],[4,7,1,5,2,3,11,17,6,12,115,91,94,117,118,119,0]),([w31,w43,w59,w67,w80,w95,w108],[2,7,8,4,3,1,9,12,6,13,63,11,115,106,120,121,0]),([0x2200220022002200,w59,w67,w80,w95,w108],[1,7,4,2,12,19,14,6,8,11,3,30,18,41,20,10,9,115,100,96,90,84,99,0]),([w59,w67,w70,w80,w95,w108],[8,12,24,20,7,1,18,9,10,16,5,137,96,136,99,100,0]),([w27,w59,w67,w70,w80,w95,w108],[2,7,15,1,12,6,20,9,24,13,18,29,8,17,5,136,96,0]),([w27,w59,w67,w90,w95,w108],[1,18,7,15,4,2,6,17,3,12,115,91,118,119,85,0]),([w27,w31,w59,w67,w80,w95,w108],[2,7,1,4,8,6,15,9,3,12,5,52,48,103,102,96,88,0]),([w59,w67,0xeecceecceecceecc,w80,w95,w108],[4,7,1,6,2,30,14,33,8,35,3,41,10,13,115,142,90,84,99,100]),([w36,w59,w67,w80,w95,w108],[6,7,1,2,5,30,11,3,33,8,14,13,10,45,89,98,104,90,100,143,99,0]),([w52,w59,w67,w90,w95,w108],[7,1,16,2,11,6,37,5,14,18,17,10,13,25,115,118,145,119,0]),([w31,w52,w59,w67,w80,w108],[7,1,13,4,8,6,19,5,70,58,14,52,45,56,9,41,115,110,87]),([w10,w59,w67,w90,w95,w108],[1,18,4,17,2,16,10,8,11,25,6,13,115,91,153,118,0]),([w59,w63,w67,w90,w95,w108],[7,6,1,2,18,11,16,20,14,3,10,4,13,25,115,118,158,159,119,0]),([w31,w59,w67,w90,w95,w108],[6,7,11,2,1,3,4,16,8,10,25,13,118,115,120,161,91,121,0]),([w29,w59,w63,w67,w95,w108],[3,7,8,5,20,9,13,2,1,10,16,4,169,159,118,137,168,0]),([w29,w31,w59,w67,w95,w108],[3,8,7,2,1,10,4,9,13,16,5,169,159,105,120,168,0]),([w28,w59,w67,w80,w95,w108],[1,18,12,15,19,2,8,20,9,14,6,115,97,84,90,100,99,136,0]),([w59,w63,w67,0xfcf0fcf0fcf0fcf0,w95,w108],[7,20,1,9,19,11,6,5,37,66,43,14,115,110,167]),([0x30f030f030f030f0,w59,w63,w67,w95,w108],[20,1,7,11,3,5,16,4,110,137,159,158]),([w31,w59,w63,w67,w80,w108],[7,20,3,8,5,14,4,9,56,19,43,45,110,115,84]),([w45,w59,w67,w80,w95,w108],[4,7,47,12,19,1,14,3,8,11,6,9,115,103,86,90,100,99]),([w31,w45,w59,w67,w80,w95,w108],[2,7,8,4,9,1,13,3,47,12,5,16,45,96,103])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G6x0_ok : K true s18_T s18_t 5 s18_D5 s18_G6x0 = true := rfl
noncomputable def s18_G6x1 : List StP := [([w59,w67,w80,w95,w108,w112],[12,14,9,2,6,34,4,16,8,147,130,99,89,90,0]),([0x0000aa000000aa00,w59,w67,w80,w95,w108],[1,4,13,15,2,30,8,6,14,9,20,18,7,41,10,115,96,90,84,146]),([w59,w67,w80,w93,w95,w108],[12,1,8,24,6,15,16,5,110,156,130,89,0]),([w59,w65,w67,w80,w95,w114],[4,6,1,2,3,14,7,8,15,28,76,39,10,9,13,115,130,0]),([w11,w59,w67,w80,w92,w108],[4,3,1,2,6,15,9,8,14,22,13,10,21,26,115,179,99,160,171,0]),([w13,w67,w80,w95,w108],[10,9,2,15,3,13,1,5,18,93,116,115,0]),([w13,w59,w67,w80,w95,w108],[1,18,12,15,19,2,8,9,14,6,115,154,100,90,84])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G6x1_ok : K true s18_T s18_t 5 s18_D5 s18_G6x1 = true := rfl
noncomputable def s18_G6x2 : List StP := [([w12,w52,w59,w67,w80,w108],[30,1,6,5,4,11,12,2,7,110,151,130,0]),([w12,w59,w67,w90,w95,w108],[10,2,25,4,11,1,17,3,5,7,15,13,23,166,131,115,91,132,0]),([w12,w29,w59,w67,w95,w108],[10,9,2,3,4,11,5,7,16,23,174,151,169,131,0]),([w12,w59,w63,w67,w80,w108],[20,1,13,4,3,19,2,9,56,7,110,130,169,0]),([w31,w59,w67,w80,w91,w108],[10,2,3,4,11,1,9,13,5,18,43,36,48,66,23,161,110,115,102,169,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G6x2_ok : K true s18_T s18_t 5 s18_D5 s18_G6x2 = true := rfl
noncomputable def s18_G6x3 : List StP := [([w43,w59,w67,w80,w91,w95,w108],[1,5,11,12,3,24,21,6,13,35,2,44,62,17,9,4,7,36,110,88,127,128,100,102,87,0]),([w12,w43,w59,w67,w80,w95,w108],[2,3,9,1,12,4,11,5,7,6,13,35,62,17,23,130,96,88,87,131,132,99,0]),([w27,w59,w67,w80,w91,w95,w108],[2,1,12,6,5,11,18,15,21,24,3,13,29,17,9,4,7,36,88,100,87,0]),([w12,w27,w59,w67,w80,w95,w108],[2,1,9,6,12,20,11,4,15,5,7,3,13,29,17,23,96,130]),([w29,w59,w67,w91,w95,w108],[3,21,2,13,10,1,5,11,16,24,4,169,156,159,127,168,89,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G6x3_ok : K true s18_T s18_t 5 s18_D5 s18_G6x3 = true := rfl
noncomputable def s18_G6x4 : List StP := [([w11,w59,w67,w83,w95,w108],[6,4,1,9,22,14,16,60,10,8,15,26,115,110,173,185,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G6x4_ok : K true s18_T s18_t 5 s18_D5 s18_G6x4 = true := rfl
noncomputable def s18_G6x5 : List StP := [([w11,w59,w67,w80,w95,w114],[3,6,4,14,7,1,39,9,22,27,8,15,26,115,110,84,0]),([w11,w32,w59,w67,w80,w95],[6,3,15,8,64,7,39,5,75,14,9,115,130,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G6x5_ok : K true s18_T s18_t 5 s18_D5 s18_G6x5 = true := rfl
noncomputable def s18_G6x6 : List StP := [([w59,0xcccc4444cccc4444,w67,w80,w95,w108],[10,4,3,14,2,1,13,8,15,30,12,27,89,141,109,90,102,96,99]),([w29,w59,w65,w67,w95,w108],[10,5,3,4,8,2,16,9,7,28,174,172,89,0]),([w9,w59,w67,w80,w95,w108],[3,39,2,21,19,1,11,10,4,12,5,8,169,178,87,88,180,179,0]),([w44,w67,w80,w95,w108],[2,10,9,4,3,13,7,1,130,93,115,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G6x6_ok : K true s18_T s18_t 5 s18_D5 s18_G6x6 = true := rfl
noncomputable def s18_G6x7 : List StP := [([w59,w67,w80,w95,w108,w111],[14,12,1,4,3,10,22,7,8,110,108,89,109,0]),([w43,w59,w67,w80,w95,w108,w111],[1,5,4,2,12,3,9,7,10,17,88,108,111,0]),([w59,w67,w80,w95,w108,w109],[14,4,12,2,6,22,1,15,20,7,139,99,140,138,90,96,0]),([w27,w59,w67,w80,w95,w108,w109],[2,5,4,1,12,6,10,9,18,22,15,29,17,7,88,141,85,133,0]),([w59,w67,w80,w95,w99,w108],[10,4,3,5,21,2,11,39,24,33,1,93,178,88,87,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G6x7_ok : K true s18_T s18_t 5 s18_D5 s18_G6x7 = true := rfl
noncomputable def s18_G6x8 : List StP := [([0x7777000077770000,w43,w59,w67,w80,w95,w108],[1,5,4,2,12,3,9,7,6,17,88,114,107,101,93,0]),([w27,w32,w59,w67,w80,w95,w108],[2,5,1,7,6,12,18,4,3,9,8,40,17,26,111,88,100,136,0]),([w11,w59,w67,w90,w95,w108],[4,3,5,1,2,6,15,8,25,16,7,10,9,54,115,164,118,122,165,119,0]),([w11,w29,w59,w67,w95,w108],[3,5,6,11,4,2,1,9,8,7,33,10,26,139,89,93,159,169,123,0]),([0x0000cc000000cc00,w59,w67,w80,w95,w108],[6,1,9,5,8,3,15,19,2,4,20,10,14,12,7,21,89,90,84,96,87,88,178,0]),([w11,w59,w67,w80,w95,w108],[3,1,5,6,8,9,15,2,4,22,10,14,7,89,100,179,173,112,90,0]),([w11,w59,w67,w80,w96,w108],[4,3,1,2,9,15,8,6,14,22,10,43,23,21,26,115,185,187,179,178,144,0]),([0x00cccccc00cccccc,w59,w67,w80,w95,w108],[10,2,1,21,15,5,7,8,33,18,48,93,89,179,87,88,84,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G6x8_ok : K true s18_T s18_t 5 s18_D5 s18_G6x8 = true := rfl
noncomputable def s18_G6x9 : List StP := [([w59,w67,w80,w92,w108],[3,10,9,2,5,8,1,19,4,15,21,115,160,171,189,96,179,99,181,0]),([w59,w64,w67,w80,w108],[2,10,9,4,3,5,13,11,7,1,130,93,190,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G6x9_ok : K true s18_T s18_t 5 s18_D5 s18_G6x9 = true := rfl
noncomputable def s18_G6x10 : List StP := [([w11,w59,w67,w75,w95,w108],[14,3,8,6,22,4,2,1,15,13,7,10,21,26,139,89,168,90,188,169,123,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G6x10_ok : K true s18_T s18_t 5 s18_D5 s18_G6x10 = true := rfl
noncomputable def s18_G6x11 : List StP := [([w32,w43,w59,w67,w80,w95,w108],[1,5,4,2,3,7,12,9,6,13,35,17,115,107,101,126,109,0]),([w27,w59,w67,0xdddd0000dddd0000,w80,w95,w108],[2,5,1,4,12,6,10,9,18,3,13,15,29,17,7,88,112]),([w59,w67,0xeeeecccceeeecccc,w80,w95,w108],[14,8,4,6,3,22,33,11,108,93,96,102]),([w59,w67,0xcccceeeecccceeee,w80,w95,w108],[7,4,1,6,2,13,14,30,8,11,35,12,115,111,100,99,90,84,102,96]),([w59,w67,w80,w95,w108,w110],[3,13,1,6,4,19,9,2,8,36,7,110,130,84,90,134,88,0]),([w59,w67,w80,w91,w95,w114],[3,1,21,6,27,7,5,11,24,18,15,23,8,36,110,93,115,178,0]),([w12,w59,w67,w80,w95,w114],[1,3,21,6,11,27,2,5,15,110,130,131,0]),([w59,w67,w80,w92,w95,w108],[3,8,21,2,19,1,10,15,5,169,130,87,88,110,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G6x11_ok : K true s18_T s18_t 5 s18_D5 s18_G6x11 = true := rfl
noncomputable def s18_G6x12 : List StP := [([0x0000888800008888,w59,w67,w80,w95,w108],[1,5,12,22,3,10,8,2,15,4,14,6,13,7,89,90,84,102,112,96,107,0]),([0x0000222200002222,w59,w67,w80,w95,w108],[1,18,7,12,22,2,6,4,8,14,11,3,13,15,41,20,10,115,90,84,102,96,112]),([0x4444cccc4444cccc,w59,w67,w80,w95,w108],[6,4,14,1,2,8,15,22,3,33,7,89,100,112,84,90,102,96,0]),([w10,w32,w59,w67,w80,w95],[13,18,12,1,2,8,11,19,15,7,39,40,28,65,14,115,130,141]),([w29,w32,w59,w67,w95,w108],[10,14,3,4,2,7,16,9,8,26,174,114,126,123,159,89,0]),([0x2222aaaa2222aaaa,w59,w67,w80,w95,w108],[4,9,1,13,15,2,18,10,115,93,182,96]),([0xaaaa8888aaaa8888,w59,w67,w80,w95,w108],[4,7,47,12,22,1,14,3,8,11,6,115,107,90,84,102,96]),([0xaaaa2222aaaa2222,w59,w67,w80,w95,w108],[4,1,15,12,22,2,8,14,6,3,115,112,184,90,96,102]),([w44,w59,w67,w80,w95,w108],[14,8,4,9,2,1,12,11,6,7,16,114,88,96,102,93])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G6x12_ok : K true s18_T s18_t 5 s18_D5 s18_G6x12 = true := rfl
noncomputable def s18_G6x13 : List StP := [([w59,w67,w80,w95,w108,w113],[2,10,3,9,5,1,4,19,14,8,130,99,88,87,84,90,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G6x13_ok : K true s18_T s18_t 5 s18_D5 s18_G6x13 = true := rfl
noncomputable def s18_G6x14 : List StP := [([w43,w59,w67,w80,w95,w108,w114],[1,5,4,2,7,3,9,6,22,63,12,115,111,122,123,0]),([w27,w59,w67,w80,w95,w108,w114],[2,5,1,4,7,6,9,18,3,22,81,40,28,12,8,99,100,88,87,0]),([w53,w59,w67,w80,w95,w114],[5,28,1,6,3,4,49,40,47,15,8,11,152,93,108]),([w10,w59,w67,w80,w95,w114],[1,18,49,22,7,8,11,6,27,39,40,65,74,13,14,115,110,87]),([w59,w67,w90,w95,w108,w114],[3,5,4,10,2,1,25,7,9,93,115,162,91,123,0]),([w29,w59,w67,w95,w108,w114],[14,4,6,3,2,1,7,9,33,10,25,28,108,89,168,169,159,122,0]),([w59,w67,w80,w94,w95,w108],[39,3,21,2,19,11,1,20,10,24,4,169,178,87,88,0]),([w59,w67,w80,w95,w108,w114],[3,10,2,5,4,1,9,7,22,8,100,122,178,107,89,123])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G6x14_ok : K true s18_T s18_t 5 s18_D5 s18_G6x14 = true := rfl
noncomputable def s18_D6 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s18_G6x0) (BL [])) (BL s18_G6x1)) (BN (BL s18_G6x2) (BL s18_G6x3))) (BL s18_G6x4)) (BL s18_G6x5)) (BN (BN (BL []) (BN (BN (BL s18_G6x6) (BL s18_G6x7)) (BN (BL s18_G6x8) (BL s18_G6x9)))) (BN (BL s18_G6x10) (BN (BL s18_G6x11) (BN (BN (BL []) (BL s18_G6x12)) (BN (BL s18_G6x13) (BL s18_G6x14)))))))
theorem s18_I6 : LevelNT true s18_T 6 s18_D6 := (LN (LN (LN (LN (LN (LN (LL s18_B s18_W s18_I5 s18_G6x0_ok) levelEmpty) (LL s18_B s18_W s18_I5 s18_G6x1_ok)) (LN (LL s18_B s18_W s18_I5 s18_G6x2_ok) (LL s18_B s18_W s18_I5 s18_G6x3_ok))) (LL s18_B s18_W s18_I5 s18_G6x4_ok)) (LL s18_B s18_W s18_I5 s18_G6x5_ok)) (LN (LN levelEmpty (LN (LN (LL s18_B s18_W s18_I5 s18_G6x6_ok) (LL s18_B s18_W s18_I5 s18_G6x7_ok)) (LN (LL s18_B s18_W s18_I5 s18_G6x8_ok) (LL s18_B s18_W s18_I5 s18_G6x9_ok)))) (LN (LL s18_B s18_W s18_I5 s18_G6x10_ok) (LN (LL s18_B s18_W s18_I5 s18_G6x11_ok) (LN (LN levelEmpty (LL s18_B s18_W s18_I5 s18_G6x12_ok)) (LN (LL s18_B s18_W s18_I5 s18_G6x13_ok) (LL s18_B s18_W s18_I5 s18_G6x14_ok)))))))
noncomputable def s18_G7x0 : List StP := [([w43,w59,w67,w80,w95,w108],[8,14,4,1,7,46,2,9,11,6,3,95,101,89,100,90,0]),([w27,w59,w67,w80,w95,w108],[8,14,46,2,15,1,9,18,4,7,6,3,10,95,136,115,100,0]),([w52,w59,w67,w80,w95,w108],[8,30,9,2,1,7,5,11,6,95,130,110,102,115,0]),([w53,w59,w67,w80,w95,w108],[22,14,47,4,3,6,8,10,130,95,93,0]),([w10,w59,w67,w80,w95,w108],[14,12,2,8,19,1,4,18,11,10,28,95,110,100,116,115,0]),([w59,w67,w90,w95,w108],[3,5,4,8,10,2,1,17,25,7,11,13,90,91,118,93,84,0]),([w29,w59,w67,w95,w108],[14,8,12,4,6,9,3,2,1,7,11,16,10,95,159,90,0]),([w59,w63,w67,w80,w95,w108],[6,2,8,7,9,19,3,20,1,18,10,4,11,102,115,158,167,130,97,110,84,90,0]),([w31,w59,w67,w80,w95,w108],[6,2,7,3,8,1,9,19,4,5,11,102,110,120,121,103,130,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G7x0_ok : K true s18_T s18_t 6 s18_D6 s18_G7x0 = true := rfl
noncomputable def s18_G7x1 : List StP := [([w59,w67,w80,w91,w95,w108],[21,10,2,13,11,3,1,5,24,4,93,102,154,87,0]),([w12,w59,w67,w80,w95,w108],[2,10,9,3,19,4,11,5,7,23,130,150,131,132,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G7x1_ok : K true s18_T s18_t 6 s18_D6 s18_G7x1 = true := rfl
noncomputable def s18_G7x2 : List StP := [([w59,w65,w67,w80,w95,w108],[10,2,4,13,12,8,3,5,9,7,27,130,93,141,115,90,84,0]),([w59,w67,w80,w95,w108,w114],[3,10,2,5,4,1,9,7,22,27,8,152,122,100,178,123,110,107,0]),([w11,w59,w67,w80,w95,w108],[3,1,5,6,8,15,21,4,22,14,7,26,110,115,100,164,173,179,87,84,90,102,0]),([w32,w59,w67,w80,w95,w108],[2,10,13,7,12,4,5,3,9,8,26,130,93,111,87,102,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G7x2_ok : K true s18_T s18_t 6 s18_D6 s18_G7x2 = true := rfl
noncomputable def s18_D7 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s18_G7x0) (BL [])) (BL [])) (BL s18_G7x1)) (BL [])) (BL [])) (BL s18_G7x2))
theorem s18_I7 : LevelNT true s18_T 7 s18_D7 := (LN (LN (LN (LN (LN (LN (LL s18_B s18_W s18_I6 s18_G7x0_ok) levelEmpty) levelEmpty) (LL s18_B s18_W s18_I6 s18_G7x1_ok)) levelEmpty) levelEmpty) (LL s18_B s18_W s18_I6 s18_G7x2_ok))
noncomputable def s18_G8x0 : List StP := [([w59,w67,w80,w95,w108],[12,3,10,2,5,8,1,19,7,4,9,11,90,84,87,102,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G8x0_ok : K true s18_T s18_t 7 s18_D7 s18_G8x0 = true := rfl
noncomputable def s18_D8 : BTree StP := (BL s18_G8x0)
theorem s18_I8 : LevelNT true s18_T 8 s18_D8 := (LL s18_B s18_W s18_I7 s18_G8x0_ok)
theorem s18_L : LowN true s18_R s18_T 9 := lowSearchT s18_B s18_I8 0 rfl
def s19_T : Nat := 0xa8ccf888a8ccf888
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,4,12),(4,2,18)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_slice : SliceN true s19_R s19_T (0x00000000f0f0f0f0,6,[0,1,3,4]) := mkSlice (w := 4) s19_B s14_B s14_L rfl
theorem s19_L : LowN true s19_R s19_T 7 := lowProjected (k := 6) s19_B s19_slice (by decide)
def s20_T : Nat := 0x1ffe1ffe1ffe1ffe
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_slice : SliceN true s20_R s20_T (0x0000000000003333,5,[0,2,3]) := mkSlice (w := 0) s20_B s0_B s0_L rfl
theorem s20_L : LowN true s20_R s20_T 6 := lowProjected (k := 5) s20_B s20_slice (by decide)
def s21_T : Nat := 0xaaecaaecaaecaaec
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_slice : SliceN true s21_R s21_T (0x0000000000000f0f,3,[0,1,3]) := mkSlice (w := 0) s21_B s13_B s13_L rfl
theorem s21_L : LowN true s21_R s21_T 4 := lowProjected (k := 3) s21_B s21_slice (by decide)
def s22_T : Nat := 0xa8cca8cca8cca8cc
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_slice : SliceN true s22_R s22_T (0x000000000000f0f0,3,[0,1,3]) := mkSlice (w := 4) s22_B s13_B s13_L rfl
theorem s22_L : LowN true s22_R s22_T 4 := lowProjected (k := 3) s22_B s22_slice (by decide)
def s23_T : Nat := 0x07afafa807afafa8
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,0,16)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
def s23_Z : List SliceD := [(0x0000000033333333,6,[0,3,4,2]),(0x00000000aaaaaaaa,6,[1,2,3,4]),(0x000000000f0f0f0f,6,[3,4,0,1]),(0x000000000000ffff,4,[0,3,1,2]),(0x00000000ff00ff00,4,[4,2,1,0]),(0x0000000000ff00ff,4,[0,4,1,2]),(0x00000000cccccccc,6,[0,2,3,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_Y : ∀ q ∈ s23_Z, SliceN true s23_R s23_T q := by
  unfold s23_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s23_B s3_B s3_L rfl,mkSlice (w := 1) s23_B s20_B s20_L rfl,mkSlice (w := 0) s23_B s1_B s1_L rfl,mkSlice (w := 0) s23_B s21_B s21_L rfl,phaseSlice (w := 8) (flip := true) s22_B s22_L rfl,mkSlice (w := 0) s23_B s21_B s21_L rfl,mkSlice (w := 2) s23_B s4_B s4_L rfl,by simp⟩
def s23_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (0,[])) (RL (0,[(2,1,2)]))) (RL (1,[(0,2,3),(1,2,3)]))) (RN (RN (RL (1,[(0,2,3)])) (RL (2,[(3,0,1)]))) (RL (0,[(1,1,2)])))) (RN (RN (RN (RL (2,[])) (RL (1,[(3,2,3)]))) (RL (4,[]))) (RN (RL (3,[])) (RL (2,[(1,0,1)]))))) (RN (RN (RN (RN (RL (1,[])) (RL (6,[]))) (RL (2,[(0,0,1),(1,0,1)]))) (RN (RL (2,[(0,0,1)])) (RL (1,[(1,2,3)])))) (RN (RN (RN (RL (0,[(0,1,2)])) (RL (0,[(3,1,2)]))) (RL (5,[]))) (RN (RL (2,[(2,0,1)])) (RL (1,[(2,2,3)]))))))
def s23_t : Tabs := (21,23,s23_C.map (mkCut true s23_Z),(RN (RN (RN (RN (RN (RL (3,1)) (RL (13,29))) (RL (13,12))) (RN (RN (RL (3,2)) (RL (26,27))) (RL (21,20)))) (RN (RN (RN (RL (25,27)) (RL (21,29))) (RL (16,20))) (RN (RN (RL (5,4)) (RL (18,2))) (RL (8,12))))) (RN (RN (RN (RN (RL (10,14)) (RL (9,1))) (RL (16,0))) (RN (RN (RL (5,1)) (RL (17,1))) (RL (3,27)))) (RN (RN (RN (RL (11,27)) (RL (24,28))) (RL (19,27))) (RN (RL (8,0)) (RL (10,2)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_W : TabsP true s23_R s23_T s23_t := ⟨cutsGoodT s23_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s23_D4 : BTree StP := BL []
theorem s23_I4 : LevelNT true s23_T 4 s23_D4 := levelEmpty
noncomputable def s23_G5x0 : List StP := [([w59,w67,w80,w91,w115],[7,21,1,15,4,8,17,6,3,2,18,16,20,14,32,33,30,34])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_G5x0_ok : K true s23_T s23_t 4 s23_D4 s23_G5x0 = true := rfl
noncomputable def s23_D5 : BTree StP := (BL s23_G5x0)
theorem s23_I5 : LevelNT true s23_T 5 s23_D5 := (LL s23_B s23_W s23_I4 s23_G5x0_ok)
noncomputable def s23_G6x0 : List StP := [([w59,w67,w80,w91,w95,w108],[7,21,1,15,3,8,10,20,2,23,16,12,4,35,28,29,27,30,0]),([w59,w67,w80,w95,w108,w115],[7,1,15,3,6,4,12,9,5,17,19,2,13,11,37,38,35,30,36,0]),([w12,w59,w67,w80,w95,w108],[5,1,6,9,2,10,12,3,22,11,13,8,4,14,35,40,31,39,41,30,38]),([w15,w59,w67,w80,w95,w108],[5,1,6,13,8,11,4,2,3,18,9,12,10,14,30,43,44,42,41,38,35])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_G6x0_ok : K true s23_T s23_t 5 s23_D5 s23_G6x0 = true := rfl
noncomputable def s23_D6 : BTree StP := (BL s23_G6x0)
theorem s23_I6 : LevelNT true s23_T 6 s23_D6 := (LL s23_B s23_W s23_I5 s23_G6x0_ok)
noncomputable def s23_G7x0 : List StP := [([w59,w67,w80,w95,w108],[7,19,17,16,1,10,2,3,11,5,9,13,26,24,25,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_G7x0_ok : K true s23_T s23_t 6 s23_D6 s23_G7x0 = true := rfl
noncomputable def s23_D7 : BTree StP := (BL s23_G7x0)
theorem s23_I7 : LevelNT true s23_T 7 s23_D7 := (LL s23_B s23_W s23_I6 s23_G7x0_ok)
theorem s23_L : LowN true s23_R s23_T 8 := lowSearchT s23_B s23_I7 0 rfl
def s24_T : Nat := 0xaaacaaacaaacaaac
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_slice : SliceN true s24_R s24_T (0x00000000000000ff,3,[0,1,2]) := mkSlice (w := 0) s24_B s13_B s13_L rfl
theorem s24_L : LowN true s24_R s24_T 4 := lowProjected (k := 3) s24_B s24_slice (by decide)
def s25_T : Nat := 0xacccacccacccaccc
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_slice : SliceN true s25_R s25_T (0x000000000000f0f0,3,[0,1,3]) := mkSlice (w := 4) s25_B s13_B s13_L rfl
theorem s25_L : LowN true s25_R s25_T 4 := lowProjected (k := 3) s25_B s25_slice (by decide)
def s26_T : Nat := 0x8888b8f08888b8f0
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11),(4,3,19)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
def s26_Z : List SliceD := [(0x00000000cccccccc,4,[0,2,3,4]),(0x000000000000ffff,4,[0,2,1,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_Y : ∀ q ∈ s26_Z, SliceN true s26_R s26_T q := by
  unfold s26_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 2) s26_B s24_B s24_L rfl,mkSlice (w := 0) s26_B s25_B s25_L rfl,by simp⟩
def s26_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s26_t : Tabs := (2,14,s26_C.map (mkCut true s26_Z),(RN (RN (RN (RN (RL (4,0)) (RL (12,14))) (RN (RL (6,14)) (RL (19,17)))) (RN (RN (RL (5,1)) (RL (15,14))) (RL (11,10)))) (RN (RN (RN (RL (4,20)) (RL (12,28))) (RN (RL (11,3)) (RL (19,18)))) (RN (RN (RL (6,2)) (RL (19,3))) (RL (12,8))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_W : TabsP true s26_R s26_T s26_t := ⟨cutsGoodT s26_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s26_D4 : BTree StP := BL []
theorem s26_I4 : LevelNT true s26_T 4 s26_D4 := levelEmpty
noncomputable def s26_G5x0 : List StP := [([w59,w67,w80,w95,w108],[9,13,7,1,5,2,12,6,14,3,10,11,4,8,15,16])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_G5x0_ok : K true s26_T s26_t 4 s26_D4 s26_G5x0 = true := rfl
noncomputable def s26_D5 : BTree StP := (BL s26_G5x0)
theorem s26_I5 : LevelNT true s26_T 5 s26_D5 := (LL s26_B s26_W s26_I4 s26_G5x0_ok)
theorem s26_L : LowN true s26_R s26_T 6 := lowSearchT s26_B s26_I5 0 rfl
def s27_T : Nat := 0x2efc2efc2efc2efc
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_slice : SliceN true s27_R s27_T (0x000000000000aaaa,5,[1,2,3]) := mkSlice (w := 1) s27_B s0_B s0_L rfl
theorem s27_L : LowN true s27_R s27_T 6 := lowProjected (k := 5) s27_B s27_slice (by decide)
def s28_T : Nat := 0x03abafa803abafa8
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,0,16)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
def s28_Z : List SliceD := [(0x0000000033333333,6,[0,3,4,2]),(0x000000000f0f0f0f,6,[0,3,4,1]),(0x00000000aaaaaaaa,6,[1,2,3,4]),(0x000000000000ffff,4,[0,3,1,2]),(0x0000000000ff00ff,4,[0,4,1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_Y : ∀ q ∈ s28_Z, SliceN true s28_R s28_T q := by
  unfold s28_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s28_B s3_B s3_L rfl,mkSlice (w := 0) s28_B s27_B s27_L rfl,mkSlice (w := 1) s28_B s20_B s20_L rfl,mkSlice (w := 0) s28_B s21_B s21_L rfl,mkSlice (w := 0) s28_B s24_B s24_L rfl,by simp⟩
def s28_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (0,[])) (RL (2,[(3,2,3)]))) (RL (1,[(2,1,2)]))) (RN (RL (1,[(0,1,2),(3,4,0)])) (RL (0,[(1,1,2)])))) (RN (RN (RN (RL (2,[])) (RL (1,[(3,1,2)]))) (RL (2,[(1,2,3)]))) (RN (RL (1,[(0,1,2)])) (RL (0,[(2,1,2)]))))) (RN (RN (RN (RN (RL (1,[])) (RL (0,[(3,1,2)]))) (RL (4,[]))) (RN (RL (3,[])) (RL (2,[(2,2,3)])))) (RN (RN (RL (2,[(0,2,3)])) (RL (1,[(1,1,2)]))) (RN (RL (0,[(0,1,2)])) (RL (1,[(2,1,2),(1,4,3)]))))))
def s28_t : Tabs := (19,26,s28_C.map (mkCut true s28_Z),(RN (RN (RN (RN (RN (RL (13,12)) (RL (21,29))) (RN (RL (5,4)) (RL (13,31)))) (RN (RN (RL (5,1)) (RL (10,18))) (RL (8,12)))) (RN (RN (RN (RL (24,26)) (RL (3,27))) (RL (16,0))) (RN (RN (RL (16,18)) (RL (8,2))) (RL (19,27))))) (RN (RN (RN (RN (RL (19,18)) (RL (3,2))) (RN (RL (10,26)) (RL (24,28)))) (RN (RN (RL (10,14)) (RL (17,1))) (RL (10,2)))) (RN (RN (RN (RL (3,1)) (RL (9,1))) (RL (8,0))) (RN (RN (RL (16,20)) (RL (8,26))) (RL (13,29)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_W : TabsP true s28_R s28_T s28_t := ⟨cutsGoodT s28_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s28_D4 : BTree StP := BL []
theorem s28_I4 : LevelNT true s28_T 4 s28_D4 := levelEmpty
noncomputable def s28_G5x0 : List StP := [([w13,w67,w80,w95,w108],[9,7,13,12,10,22,2,8,4,20,6,14,1,3,5,31,32]),([w59,0xccccffccccccffcc,w80,w95,w108],[9,7,13,23,17,24,2,8,4,11,25,5,1,3,42])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_G5x0_ok : K true s28_T s28_t 4 s28_D4 s28_G5x0 = true := rfl
noncomputable def s28_D5 : BTree StP := (BL s28_G5x0)
theorem s28_I5 : LevelNT true s28_T 5 s28_D5 := (LL s28_B s28_W s28_I4 s28_G5x0_ok)
noncomputable def s28_G6x0 : List StP := [([w59,w67,w80,w91,w95,w108],[9,7,13,12,2,11,5,3,6,26,14,1,15,10,21,32,30,33,34,36,0]),([w59,w67,w80,w95,w108,w115],[9,7,13,2,15,4,5,10,16,17,1,6,3,8,21,38,37,36,32,39]),([w12,w59,w67,w80,w95,w108],[18,4,5,1,6,11,15,3,22,8,2,12,10,19,36,41,35,40,38,32,0]),([w15,w59,w67,w80,w95,w108],[18,4,5,7,8,12,10,2,1,6,16,14,20,3,15,11,19,32,45,43,44,38,36])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_G6x0_ok : K true s28_T s28_t 5 s28_D5 s28_G6x0 = true := rfl
noncomputable def s28_D6 : BTree StP := (BL s28_G6x0)
theorem s28_I6 : LevelNT true s28_T 6 s28_D6 := (LL s28_B s28_W s28_I5 s28_G6x0_ok)
noncomputable def s28_G7x0 : List StP := [([w59,w67,w80,w95,w108],[9,16,17,14,7,6,11,4,8,1,2,3,28,27,29,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_G7x0_ok : K true s28_T s28_t 6 s28_D6 s28_G7x0 = true := rfl
noncomputable def s28_D7 : BTree StP := (BL s28_G7x0)
theorem s28_I7 : LevelNT true s28_T 7 s28_D7 := (LL s28_B s28_W s28_I6 s28_G7x0_ok)
theorem s28_L : LowN true s28_R s28_T 8 := lowSearchT s28_B s28_I7 0 rfl
def s29_T : Nat := 0x0ac00ac00ac00ac0
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s29_slice : SliceN true s29_R s29_T (0x000000000000aaaa,4,[1,3,2]) := mkSlice (w := 1) s29_B s12_B s12_L rfl
theorem s29_L : LowN true s29_R s29_T 5 := lowProjected (k := 4) s29_B s29_slice (by decide)
def s30_T : Nat := 0x98b8d8f098b8d8f0
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11),(4,3,19)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := rfl
def s30_Z : List SliceD := [(0x0000000000cc00cc,3,[0,2,4]),(0x000000000000aaaa,3,[1,2,3]),(0x00000000aaaaaaaa,4,[1,2,4,3]),(0x00000000cccccccc,4,[0,2,3,4]),(0x00000000f0f0f0f0,5,[3,4,1,0]),(0x00000000ff00ff00,5,[1,0,2,4]),(0x00000000ffff0000,5,[0,1,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_Y : ∀ q ∈ s30_Z, SliceN true s30_R s30_T q := by
  unfold s30_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 2) s30_B s13_B s13_L rfl,mkSlice (w := 1) s30_B s13_B s13_L rfl,mkSlice (w := 1) s30_B s21_B s21_L rfl,mkSlice (w := 2) s30_B s21_B s21_L rfl,phaseSlice (w := 4) (flip := true) s29_B s29_L rfl,mkSlice (w := 8) s30_B s17_B s17_L rfl,mkSlice (w := 16) s30_B s17_B s17_L rfl,by simp⟩
def s30_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (4,[(3,1,2)]))) (RL (4,[]))) (RN (RL (2,[])) (RL (6,[(0,0,3)])))) (RN (RN (RN (RL (1,[])) (RL (5,[(0,0,3)]))) (RL (5,[]))) (RN (RL (3,[])) (RL (6,[])))))
def s30_t : Tabs := (10,22,s30_C.map (mkCut true s30_Z),(RN (RN (RN (RN (RN (RL (4,0)) (RL (14,22))) (RL (20,22))) (RN (RN (RL (11,9)) (RL (21,29))) (RL (4,22)))) (RN (RN (RN (RL (6,22)) (RL (19,17))) (RL (11,10))) (RN (RL (19,3)) (RL (7,3))))) (RN (RN (RN (RN (RL (5,13)) (RL (15,13))) (RL (6,2))) (RN (RN (RL (12,13)) (RL (23,22))) (RL (5,1)))) (RN (RN (RN (RL (11,3)) (RL (20,16))) (RL (4,13))) (RN (RL (19,18)) (RL (14,13)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_W : TabsP true s30_R s30_T s30_t := ⟨cutsGoodT s30_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s30_D4 : BTree StP := BL []
theorem s30_I4 : LevelNT true s30_T 4 s30_D4 := levelEmpty
noncomputable def s30_G5x0 : List StP := [([w43,w59,w67,w80,w95,w108],[1,2,3,15,4,7,9,6,11,5,16,17,23,24]),([w52,w59,w67,w80,w108],[1,19,3,7,2,8,5,9,14,4,21,22,20,12,23,29,28]),([w59,w65,w67,w80,w95],[1,11,5,2,4,3,7,6,10,18,8,13,24,32,31])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_G5x0_ok : K true s30_T s30_t 4 s30_D4 s30_G5x0 = true := rfl
noncomputable def s30_D5 : BTree StP := (BL s30_G5x0)
theorem s30_I5 : LevelNT true s30_T 5 s30_D5 := (LL s30_B s30_W s30_I4 s30_G5x0_ok)
noncomputable def s30_G6x0 : List StP := [([w59,w67,w80,w95,w108],[6,8,9,5,1,3,2,10,4,28,30,27,25,26,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_G6x0_ok : K true s30_T s30_t 5 s30_D5 s30_G6x0 = true := rfl
noncomputable def s30_D6 : BTree StP := (BL s30_G6x0)
theorem s30_I6 : LevelNT true s30_T 6 s30_D6 := (LL s30_B s30_W s30_I5 s30_G6x0_ok)
theorem s30_L : LowN true s30_R s30_T 7 := lowSearchT s30_B s30_I6 0 rfl
def s31_T : Nat := 0x08b808b808b808b8
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := rfl
def s31_Z : List SliceD := [(0x000000000000aaaa,3,[1,2,3]),(0x00000000000000ff,3,[0,2,1])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s31_Y : ∀ q ∈ s31_Z, SliceN true s31_R s31_T q := by
  unfold s31_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 1) s31_B s5_B s5_L rfl,mkSlice (w := 0) s31_B s13_B s13_L rfl,by simp⟩
def s31_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s31_t : Tabs := (2,11,s31_C.map (mkCut true s31_Z),(RN (RN (RN (RN (RL (4,0)) (RL (3,1))) (RL (7,6))) (RN (RN (RL (4,6)) (RL (11,10))) (RL (11,15)))) (RN (RN (RN (RL (3,2)) (RL (11,9))) (RL (7,15))) (RN (RL (4,12)) (RL (3,0))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s31_W : TabsP true s31_R s31_T s31_t := ⟨cutsGoodT s31_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s31_D2 : BTree StP := BL []
theorem s31_I2 : LevelNT true s31_T 2 s31_D2 := levelEmpty
noncomputable def s31_G3x0 : List StP := [([w43,w67,w80,w95],[1,7,4,6,8]),([w14,w59,w67,w80],[2,3,9,5,1])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s31_G3x0_ok : K true s31_T s31_t 2 s31_D2 s31_G3x0 = true := rfl
noncomputable def s31_D3 : BTree StP := (BL s31_G3x0)
theorem s31_I3 : LevelNT true s31_T 3 s31_D3 := (LL s31_B s31_W s31_I2 s31_G3x0_ok)
noncomputable def s31_G4x0 : List StP := [([w59,w67,w80,w95],[3,10,2,1,7,4,6,5,11,12,13,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s31_G4x0_ok : K true s31_T s31_t 3 s31_D3 s31_G4x0 = true := rfl
noncomputable def s31_D4 : BTree StP := (BL s31_G4x0)
theorem s31_I4 : LevelNT true s31_T 4 s31_D4 := (LL s31_B s31_W s31_I3 s31_G4x0_ok)
theorem s31_L : LowN true s31_R s31_T 5 := lowSearchT s31_B s31_I4 0 rfl
def s32_T : Nat := 0x88f088f088f088f0
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s32_slice : SliceN true s32_R s32_T (0x000000000000aaaa,3,[1,2,3]) := mkSlice (w := 1) s32_B s13_B s13_L rfl
theorem s32_L : LowN true s32_R s32_T 4 := lowProjected (k := 3) s32_B s32_slice (by decide)
def s33_T : Nat := 0x08b8fff008b8fff0
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,0,4),(3,0,8),(4,3,19)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := rfl
def s33_Z : List SliceD := [(0x00000000cccccccc,6,[0,2,3,4]),(0x00000000aaaaaaaa,6,[1,2,3,4]),(0x0000000055555555,4,[2,3,1,4]),(0x00000000aaaa0000,3,[1,2,3]),(0x00000000ffff0000,5,[0,1,2,3]),(0x0000000000ff0000,3,[0,2,1]),(0x0000000088888888,5,[2,3,4]),(0x0000000011111111,3,[2,3,4]),(0x0000000000ff00ff,4,[0,2,1,4]),(0x0000000000cc00cc,3,[0,2,4]),(0x000000000f0f0f0f,4,[0,1,3,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s33_Y : ∀ q ∈ s33_Z, SliceN true s33_R s33_T q := by
  unfold s33_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 2) s33_B s3_B s3_L rfl,mkSlice (w := 1) s33_B s27_B s27_L rfl,mkSlice (w := 0) s33_B s7_B s7_L rfl,mkSlice (w := 17) s33_B s5_B s5_L rfl,mkSlice (w := 16) s33_B s31_B s31_L rfl,mkSlice (w := 16) s33_B s13_B s13_L rfl,mkSlice (w := 3) s33_B s0_B s0_L rfl,mkSlice (w := 0) s33_B s5_B s5_L rfl,mkSlice (w := 0) s33_B s25_B s25_L rfl,mkSlice (w := 2) s33_B s13_B s13_L rfl,mkSlice (w := 0) s33_B s32_B s32_L rfl,by simp⟩
def s33_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (0,[(0,1,3)]))) (RL (0,[(0,1,2)]))) (RN (RN (RL (6,[])) (RL (0,[(0,2,3)]))) (RL (1,[(1,1,2)])))) (RN (RN (RN (RL (3,[])) (RL (0,[(3,1,3),(1,4,2)]))) (RL (9,[]))) (RN (RL (1,[(2,2,3),(0,0,3)])) (RL (0,[(2,1,2)]))))) (RN (RN (RN (RN (RL (0,[(0,0,3)])) (RL (1,[(3,1,3)]))) (RL (0,[(0,1,2),(3,4,0)]))) (RN (RN (RL (1,[(0,0,3),(1,4,1)])) (RL (1,[(3,2,3)]))) (RL (1,[(2,1,3),(1,4,2)])))) (RN (RN (RN (RL (5,[])) (RL (0,[(3,1,3),(3,4,2)]))) (RL (10,[]))) (RN (RL (1,[(0,0,3),(0,2,3)])) (RL (1,[(3,1,2)])))))) (RN (RN (RN (RN (RN (RL (1,[])) (RL (1,[(0,1,3)]))) (RL (1,[(0,1,2)]))) (RN (RN (RL (7,[])) (RL (1,[(0,2,3)]))) (RL (1,[(2,2,3),(1,4,1)])))) (RN (RN (RN (RL (4,[])) (RL (1,[(3,1,3),(3,4,2)]))) (RL (1,[(2,1,2)]))) (RN (RL (4,[(2,2,3)])) (RL (1,[(2,1,2),(3,4,3)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (0,[(3,1,3)]))) (RL (8,[]))) (RN (RN (RL (4,[(0,0,1)])) (RL (0,[(3,2,3)]))) (RL (1,[(3,1,3),(1,4,2)])))) (RN (RN (RN (RL (1,[(0,0,3)])) (RL (4,[(0,2,3)]))) (RL (0,[(1,1,2)]))) (RN (RL (8,[(0,2,3)])) (RL (0,[(3,1,2)])))))))
def s33_t : Tabs := (44,70,s33_C.map (mkCut true s33_Z),(RN (RN (RN (RN (RN (RN (RN (RL (8,0)) (RL (19,24))) (RL (9,24))) (RN (RL (4,22)) (RL (4,24)))) (RN (RN (RL (6,22)) (RL (12,29))) (RN (RL (9,1)) (RL (9,17))))) (RN (RN (RN (RN (RL (19,18)) (RL (27,17))) (RL (19,31))) (RN (RL (8,2)) (RL (5,28)))) (RN (RN (RL (8,25)) (RL (19,26))) (RN (RL (8,18)) (RL (12,24)))))) (RN (RN (RN (RN (RN (RL (20,22)) (RL (23,16))) (RL (19,0))) (RN (RL (4,28)) (RL (4,30)))) (RN (RN (RL (27,26)) (RL (19,2))) (RN (RL (5,1)) (RL (10,26))))) (RN (RN (RN (RL (20,28)) (RL (8,26))) (RN (RL (21,28)) (RL (8,16)))) (RN (RN (RL (12,28)) (RL (27,18))) (RN (RL (19,25)) (RL (14,22))))))) (RN (RN (RN (RN (RN (RN (RL (4,0)) (RL (20,0))) (RL (10,2))) (RN (RL (19,3)) (RL (4,29)))) (RN (RN (RL (19,17)) (RL (13,29))) (RN (RL (20,16)) (RL (9,18))))) (RN (RN (RN (RN (RL (8,24)) (RL (27,24))) (RL (6,2))) (RN (RL (9,25)) (RL (6,0)))) (RN (RN (RL (8,1)) (RL (21,29))) (RN (RL (12,0)) (RL (12,31)))))) (RN (RN (RN (RN (RN (RL (23,22)) (RL (27,3))) (RL (19,1))) (RN (RL (23,29)) (RL (5,0)))) (RN (RN (RL (27,25)) (RL (19,16))) (RN (RL (23,31)) (RL (12,22))))) (RN (RN (RN (RL (27,31)) (RL (8,29))) (RN (RL (8,28)) (RL (8,17)))) (RN (RN (RL (20,24)) (RL (4,1))) (RN (RL (9,0)) (RL (19,22)))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s33_W : TabsP true s33_R s33_T s33_t := ⟨cutsGoodT s33_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s33_D3 : BTree StP := BL []
theorem s33_I3 : LevelNT true s33_T 3 s33_D3 := levelEmpty
noncomputable def s33_G4x0 : List StP := [([w53,w67,w80,w95,w101],[3,43,2,1,6,9,4,35,56,54,21,16]),([w30,w42,w80,w95,w108],[1,7,6,15,44,2,64,67,65,35,81]),([w42,w80,w95,w100,w108],[2,8,28,6,5,47,44,62,1,29,17,73]),([w42,w65,w80,w91,w95],[2,8,5,11,17,35,6,29,1,19,73]),([w59,w65,w80,w91,w100],[2,8,29,6,1,58,70,33,13,14,32,31,17,19]),([w59,w65,w80,w91,w102],[17,5,36,4,19,6,53,20,2,84]),([w59,w65,w80,w95,w101],[3,2,1,36,6,48,52,14,32,33,13,29,16,61,19]),([w59,w65,w80,w95,w97],[17,2,8,1,6,10,14,32,33,13,60,19])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s33_G4x0_ok : K true s33_T s33_t 3 s33_D3 s33_G4x0 = true := rfl
noncomputable def s33_D4 : BTree StP := (BL s33_G4x0)
theorem s33_I4 : LevelNT true s33_T 4 s33_D4 := (LL s33_B s33_W s33_I3 s33_G4x0_ok)
noncomputable def s33_G5x0 : List StP := [([w53,w67,w80,w95,w102,w108],[3,5,6,10,9,4,7,23,13,20,16,8,2,1,76,0]),([w14,w53,w67,w80,w95,w108],[10,5,6,9,3,4,1,2,7,45,13,21,8,30]),([w42,w65,w80,w95,w108],[2,8,1,28,5,3,6,4,11,15,79,80,82,0]),([0x0aaa0aaa0aaa0aaa,w67,w80,w95,w108],[2,11,12,9,22,3,1,27,4,38,7,25,34,77,89]),([w21,w59,w80,w95,w108],[6,2,11,3,1,12,9,27,22,7,4,26,25,91,77]),([w59,w67,w80,w95,w97,w108],[3,2,8,1,4,10,9,5,14,21,7,63,6,100,98,0]),([w59,w67,w80,w95,0xfff0ff00fff0ff00,w108],[3,2,8,5,6,18,10,7,4,23,20,1])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s33_G5x0_ok : K true s33_T s33_t 4 s33_D4 s33_G5x0 = true := rfl
noncomputable def s33_G5x1 : List StP := [([w59,w67,w80,w91,w102,w108],[3,5,9,10,18,4,7,23,20,16,8,2,19,84,0]),([w15,w59,w67,w80,w102,w108],[5,10,7,19,3,4,8,1,23,20,16,9,50,51,2,49,68,97]),([w59,w67,w80,w95,w101,w108],[3,2,8,1,5,7,10,4,14,43,21,36,9,0]),([0x000f0000000f0000,w59,w67,w80,w95,w108],[4,3,1,10,9,5,6,26,18,14,13,21,16,2,98]),([w59,w67,w80,w98,w108],[3,5,2,37,1,9,57,10,4,7,25,34,84,107]),([w59,w67,w80,w95,w98,w108],[3,2,8,5,9,6,10,4,45,47,13,31,69,1])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s33_G5x1_ok : K true s33_T s33_t 4 s33_D4 s33_G5x1 = true := rfl
noncomputable def s33_G5x2 : List StP := [([w59,w65,w80,0xfcfcf0f0fcfcf0f0,w95,w108],[5,1,6,7,15,3,8,10,20,17,81,80]),([w23,w59,w67,w73,w80,w108],[4,3,1,10,5,9,7,26,18,14,41,21,15,2,24,98])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s33_G5x2_ok : K true s33_T s33_t 4 s33_D4 s33_G5x2 = true := rfl
noncomputable def s33_G5x3 : List StP := [([w14,w59,w65,w80,w95,w108],[5,10,6,3,4,1,8,2,7,14,13,31,17,30,24,84,0]),([w59,w65,w80,w91,w95],[11,8,12,17,2,6,1,4,22,25,15,19,86,85,71,0]),([w14,w23,w59,w67,w95,w108],[4,3,9,24,10,5,1,26,7,37,6,14,40,21,90]),([w59,w67,w73,w80,w108],[3,5,1,2,9,42,10,7,34,18,38,26,4,108,90,110,109])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s33_G5x3_ok : K true s33_T s33_t 4 s33_D4 s33_G5x3 = true := rfl
noncomputable def s33_G5x4 : List StP := [([w30,w59,w65,w80,w95,w108],[5,1,7,6,15,10,8,3,14,13,31,39,80,78,0]),([w59,w65,w80,w95,w100,w108],[5,2,8,6,28,12,13,10,39,80,83,71,0]),([w59,w65,w80,w95,w102,w108],[5,3,6,10,4,7,8,23,13,20,17,16,2,24,1,76,0]),([w59,w67,w74,w95,w102,w108],[3,5,7,10,6,18,4,23,20,16,8,26,9,1]),([w23,w59,w67,w95,w102,w108],[4,3,7,2,10,9,5,8,24,16,6,23,40,20,1,66,96]),([w23,w59,w67,w80,w98,w108],[4,3,10,5,9,15,2,37,55,41,7,1,24,108]),([w59,w67,w80,w95,0xfff0f0f0fff0f0f0,w108],[3,5,1,9,10,7,18,4,14,21,15,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s33_G5x4_ok : K true s33_T s33_t 4 s33_D4 s33_G5x4 = true := rfl
noncomputable def s33_D5 : BTree StP := (BN (BN (BN (BN (BL s33_G5x0) (BL s33_G5x1)) (BL [])) (BL s33_G5x2)) (BN (BL s33_G5x3) (BL s33_G5x4)))
theorem s33_I5 : LevelNT true s33_T 5 s33_D5 := (LN (LN (LN (LN (LL s33_B s33_W s33_I4 s33_G5x0_ok) (LL s33_B s33_W s33_I4 s33_G5x1_ok)) levelEmpty) (LL s33_B s33_W s33_I4 s33_G5x2_ok)) (LN (LL s33_B s33_W s33_I4 s33_G5x3_ok) (LL s33_B s33_W s33_I4 s33_G5x4_ok)))
noncomputable def s33_G6x0 : List StP := [([w53,w67,w80,w95,w108],[3,2,8,1,46,6,5,12,4,11,9,13,73,76,74,75,77,72,0]),([w59,w67,w72,w80,w95,w108],[2,11,9,12,22,3,1,27,4,15,8,7,16,77,87,88,93,0]),([w59,w67,w80,w95,w102,w108],[3,5,9,22,10,7,8,4,28,18,11,12,16,94,95,93,90,76,0]),([w14,w59,w67,w80,w95,w108],[5,10,6,9,3,1,8,4,2,7,11,12,30,92,99,93,84,90,95,0]),([w22,w59,w67,w80,w95,w108],[11,12,9,22,3,2,7,27,4,8,1,46,30,77,102,101,95,93]),([w59,w67,w80,w91,w95,w108],[3,5,2,8,12,9,1,11,18,4,25,6,90,76,111,112,93,0]),([w15,w59,w67,w80,w95,w108],[11,12,2,8,6,3,1,59,7,9,4,15,19,77,113,114,93,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s33_G6x0_ok : K true s33_T s33_t 5 s33_D5 s33_G6x0 = true := rfl
noncomputable def s33_G6x1 : List StP := [([w59,w65,w80,w95,w108],[5,2,8,1,28,3,6,12,4,11,17,15,78,76,80,77,71,0]),([w59,w67,w74,w80,w95,w108],[3,5,1,12,7,6,2,18,4,25,11,27,9,93,103,76,104,90,0]),([w23,w59,w67,w80,w95,w108],[4,3,1,12,11,9,2,42,7,6,76,106,105,90,93,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s33_G6x1_ok : K true s33_T s33_t 5 s33_D5 s33_G6x1 = true := rfl
noncomputable def s33_D6 : BTree StP := (BN (BL s33_G6x0) (BL s33_G6x1))
theorem s33_I6 : LevelNT true s33_T 6 s33_D6 := (LN (LL s33_B s33_W s33_I5 s33_G6x0_ok) (LL s33_B s33_W s33_I5 s33_G6x1_ok))
noncomputable def s33_G7x0 : List StP := [([w59,w67,w80,w95,w108],[3,2,1,9,22,8,7,5,12,4,11,72,71,76,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s33_G7x0_ok : K true s33_T s33_t 6 s33_D6 s33_G7x0 = true := rfl
noncomputable def s33_D7 : BTree StP := (BL s33_G7x0)
theorem s33_I7 : LevelNT true s33_T 7 s33_D7 := (LL s33_B s33_W s33_I6 s33_G7x0_ok)
theorem s33_L : LowN true s33_R s33_T 8 := lowSearchT s33_B s33_I7 0 rfl
def s34_T : Nat := 0x0aea0aea0aea0aea
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s34_B : baseOK s34_T s34_R s34_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s34_slice : SliceN true s34_R s34_T (0x000000000000cccc,3,[0,2,3]) := mkSlice (w := 2) s34_B s5_B s5_L rfl
theorem s34_L : LowN true s34_R s34_T 4 := lowProjected (k := 3) s34_B s34_slice (by decide)
def s35_T : Nat := 0xa8ccfccca8ccfccc
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,26,27),(1,0,2),(2,8,12),(3,4,12),(4,10,26)]
theorem s35_B : baseOK s35_T s35_R s35_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s35_slice : SliceN true s35_R s35_T (0x0000000055555555,4,[1,2,3,4]) := mkSlice (w := 0) s35_B s34_B s34_L rfl
theorem s35_L : LowN true s35_R s35_T 5 := lowProjected (k := 4) s35_B s35_slice (by decide)
def s36_T : Nat := 0x00889b8800889b88
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,0,8),(4,8,24)]
theorem s36_B : baseOK s36_T s36_R s36_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s36_slice : SliceN true s36_R s36_T (0x00000000f0f0f0f0,6,[0,1,3,4]) := mkSlice (w := 4) s36_B s11_B s11_L rfl
theorem s36_L : LowN true s36_R s36_T 7 := lowProjected (k := 6) s36_B s36_slice (by decide)
def s37_T : Nat := 0x002a3f2a002a3f2a
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,0,8),(4,8,24)]
theorem s37_B : baseOK s37_T s37_R s37_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s37_slice : SliceN true s37_R s37_T (0x00000000cccccccc,4,[0,3,4,2]) := mkSlice (w := 2) s37_B s6_B s6_L rfl
theorem s37_L : LowN true s37_R s37_T 5 := lowProjected (k := 4) s37_B s37_slice (by decide)
def s38_T : Nat := 0xaefaaefaaefaaefa
def s38_R : List Nat := [0,1,2,3]
def s38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s38_B : baseOK s38_T s38_R s38_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s38_slice : SliceN true s38_R s38_T (0x0000000000005555,4,[1,2,3]) := mkSlice (w := 0) s38_B s12_B s12_L rfl
theorem s38_L : LowN true s38_R s38_T 5 := lowProjected (k := 4) s38_B s38_slice (by decide)
def s39_T : Nat := 0xa8eca8eca8eca8ec
def s39_R : List Nat := [0,1,2,3]
def s39_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s39_B : baseOK s39_T s39_R s39_E = true := rfl
def s39_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s39_Y : ∀ q ∈ s39_Z, SliceN true s39_R s39_T q := by
  intro q h; cases h
def s39_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s39_t : Tabs := (0,8,s39_C.map (mkCut true s39_Z),(RN (RN (RN (RL (2,0)) (RL (5,4))) (RN (RL (2,10)) (RL (11,1)))) (RN (RN (RL (2,4)) (RL (5,9))) (RN (RL (5,1)) (RL (11,10))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s39_W : TabsP true s39_R s39_T s39_t := ⟨cutsGoodT s39_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s39_D2 : BTree StP := BL []
theorem s39_I2 : LevelNT true s39_T 2 s39_D2 := levelEmpty
noncomputable def s39_G3x0 : List StP := [([w59,w67,w80,w95],[1,8,5,4,3,2,7,6])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s39_G3x0_ok : K true s39_T s39_t 2 s39_D2 s39_G3x0 = true := rfl
noncomputable def s39_D3 : BTree StP := (BL s39_G3x0)
theorem s39_I3 : LevelNT true s39_T 3 s39_D3 := (LL s39_B s39_W s39_I2 s39_G3x0_ok)
theorem s39_L : LowN true s39_R s39_T 4 := lowSearchT s39_B s39_I3 0 rfl
def s40_T : Nat := 0x0aba0aba0aba0aba
def s40_R : List Nat := [0,1,2,3]
def s40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,4,12)]
theorem s40_B : baseOK s40_T s40_R s40_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s40_slice : SliceN true s40_R s40_T (0x0000000000003333,3,[0,2,3]) := mkSlice (w := 0) s40_B s5_B s5_L rfl
theorem s40_L : LowN true s40_R s40_T 4 := lowProjected (k := 3) s40_B s40_slice (by decide)
def stop_T : Nat := 0x0a3b3333aaf87070
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,17,25),(4,3,19),(5,0,32)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0x3333333333333333,7,[0,2,5,3,4]),(0xff00ff00ff00ff00,9,[0,4,1,2,5]),(0xf0f0f0f0f0f0f0f0,7,[5,1,3,4,0]),(0xaaaaaaaaaaaaaaaa,8,[4,3,1,2,5]),(0x0f0f0f0f0f0f0f0f,6,[0,4,5,3,1]),(0xffff0000ffff0000,8,[0,1,3,2,5]),(0x3333000033330000,6,[0,2,5,3]),(0x00000000ffffffff,7,[0,4,2,1,3]),(0x00ff00ff00ff00ff,8,[4,0,2,5,1]),(0xffffffff00000000,5,[2,1,3,4,0]),(0x0000000033333333,4,[0,2,3,4]),(0x00000000f0f0f0f0,5,[1,3,4,0]),(0xcccccccccccccccc,7,[4,0,3,2,5]),(0x5555555555555555,5,[2,3,4,5,1]),(0x2222222222222222,6,[2,5,3,4]),(0x2222000022220000,5,[2,3,5]),(0x00000000cccccccc,5,[4,0,2,3]),(0xc0c0c0c0c0c0c0c0,5,[5,3,0,4]),(0x00000000c0c0c0c0,4,[3,0,4]),(0xa0a0a0a0a0a0a0a0,4,[5,1,3,4]),(0x0303030303030303,4,[0,5,3,4]),(0x000000ff000000ff,4,[2,5,0,1]),(0x0f0f00000f0f0000,4,[0,5,1,3]),(0x0f0f0f0f00000000,4,[1,3,4,0]),(0xaaaa0000aaaa0000,6,[1,3,2,5]),(0x0000005500000055,3,[2,5,1]),(0x00aa000000aa0000,5,[1,2,5]),(0x00000000ffff0000,4,[0,2,1,3]),(0x5555000055550000,4,[2,5,1,3]),(0x00000000aaaaaaaa,4,[4,2,3,1]),(0x0000000000aa00aa,3,[4,2,1]),(0xf0f00000f0f00000,4,[5,3,1,0]),(0xcccc0000cccc0000,4,[0,3,2,5]),(0x0a0a0a0a0a0a0a0a,4,[4,5,3,1]),(0xaaaaaaaa00000000,4,[2,1,3,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_Y : ∀ q ∈ stop_Z, SliceN true stop_R stop_T q := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) stop_B s2_B s2_L rfl,mkSlice (w := 8) stop_B s18_B s18_L rfl,phaseSlice (w := 4) (flip := true) s19_B s19_L rfl,mkSlice (w := 1) stop_B s23_B s23_L rfl,mkSlice (w := 0) stop_B s26_B s26_L rfl,mkSlice (w := 16) stop_B s28_B s28_L rfl,mkSlice (w := 16) stop_B s3_B s3_L rfl,mkSlice (w := 0) stop_B s30_B s30_L rfl,mkSlice (w := 0) stop_B s33_B s33_L rfl,phaseSlice (w := 32) (flip := true) s35_B s35_L rfl,mkSlice (w := 0) stop_B s25_B s25_L rfl,phaseSlice (w := 4) (flip := true) s29_B s29_L rfl,mkSlice (w := 2) stop_B s36_B s36_L rfl,mkSlice (w := 0) stop_B s37_B s37_L rfl,mkSlice (w := 1) stop_B s1_B s1_L rfl,mkSlice (w := 17) stop_B s0_B s0_L rfl,mkSlice (w := 2) stop_B s17_B s17_L rfl,phaseSlice (w := 6) (flip := true) s38_B s38_L rfl,phaseSlice (w := 6) (flip := true) s12_B s12_L rfl,phaseSlice (w := 5) (flip := true) s22_B s22_L rfl,mkSlice (w := 0) stop_B s25_B s25_L rfl,mkSlice (w := 0) stop_B s7_B s7_L rfl,mkSlice (w := 16) stop_B s24_B s24_L rfl,phaseSlice (w := 32) (flip := true) s34_B s34_L rfl,mkSlice (w := 17) stop_B s20_B s20_L rfl,mkSlice (w := 0) stop_B s5_B s5_L rfl,mkSlice (w := 17) stop_B s0_B s0_L rfl,mkSlice (w := 16) stop_B s21_B s21_L rfl,mkSlice (w := 16) stop_B s6_B s6_L rfl,mkSlice (w := 1) stop_B s21_B s21_L rfl,mkSlice (w := 1) stop_B s13_B s13_L rfl,phaseSlice (w := 20) (flip := true) s39_B s39_L rfl,mkSlice (w := 18) stop_B s40_B s40_L rfl,mkSlice (w := 1) stop_B s21_B s21_L rfl,phaseSlice (w := 33) (flip := true) s22_B s22_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (8,[(2,2,3),(2,3,4)]))) (RL (3,[(0,0,4),(1,0,4)]))) (RN (RL (12,[(0,0,2)])) (RL (1,[(2,0,4),(1,3,4)])))) (RN (RN (RN (RL (3,[(3,3,4),(1,5,2)])) (RL (5,[(2,3,4),(3,3,4),(1,5,6)]))) (RL (1,[(0,0,4),(0,1,3),(1,5,6)]))) (RN (RL (3,[(0,0,4)])) (RL (1,[(0,1,2),(3,5,3),(1,6,4)]))))) (RN (RN (RN (RN (RL (3,[])) (RL (8,[(0,2,3),(3,5,0),(3,6,1)]))) (RL (12,[(1,3,4)]))) (RN (RL (3,[(2,3,4),(0,0,1)])) (RL (1,[(2,1,4),(1,2,3)])))) (RN (RN (RL (21,[])) (RL (1,[(2,1,3),(3,5,4)]))) (RN (RL (17,[(0,1,3)])) (RL (1,[(0,1,3),(1,2,4)])))))) (RN (RN (RN (RN (RN (RL (6,[(3,1,2)])) (RL (5,[(2,3,4),(3,5,0)]))) (RL (8,[(0,0,1),(2,1,3)]))) (RN (RL (1,[(2,3,4),(3,5,0)])) (RL (32,[])))) (RN (RN (RL (20,[])) (RL (1,[(1,3,4),(3,5,0)]))) (RN (RL (7,[(3,0,1)])) (RL (8,[(0,0,4),(0,2,3)]))))) (RN (RN (RN (RN (RL (1,[(0,0,2),(0,3,4),(3,6,0)])) (RL (8,[(2,2,3),(3,5,1)]))) (RL (1,[(0,0,1),(3,3,4),(3,6,0)]))) (RN (RL (15,[(3,0,2)])) (RL (8,[(2,2,4),(3,5,0)])))) (RN (RN (RL (1,[(0,0,3),(0,0,1),(3,5,1)])) (RL (1,[(2,0,4),(3,2,3),(2,5,6)]))) (RN (RL (1,[(2,1,4),(2,0,3),(1,5,6)])) (RL (10,[(0,2,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (6,[])) (RL (1,[(0,1,3)]))) (RL (5,[(2,0,4),(3,5,3)]))) (RN (RL (1,[(0,1,4),(2,5,3)])) (RL (1,[(1,2,3),(0,5,0)])))) (RN (RN (RL (15,[])) (RL (16,[(0,0,3)]))) (RN (RL (3,[(0,0,4),(2,5,3)])) (RL (1,[(0,1,2),(0,3,4),(3,6,0)]))))) (RN (RN (RN (RN (RL (12,[(0,3,4),(1,5,1)])) (RL (7,[(3,1,2)]))) (RL (1,[(0,0,1),(1,3,4),(0,6,0)]))) (RN (RL (2,[(0,3,4),(0,2,3)])) (RL (1,[(3,2,3),(3,5,1)])))) (RN (RN (RL (3,[(1,3,4),(0,5,0)])) (RL (1,[(1,0,4),(2,1,4),(3,6,0)]))) (RN (RL (14,[(0,2,3)])) (RL (12,[(0,3,4),(0,0,2)])))))) (RN (RN (RN (RN (RN (RL (6,[(0,1,2)])) (RL (1,[(0,3,4),(3,5,0),(3,6,2)]))) (RL (12,[(0,3,4),(3,5,1)]))) (RN (RL (1,[(0,0,1),(2,0,4),(0,6,3)])) (RL (8,[(1,2,4)])))) (RN (RN (RL (3,[(0,0,3)])) (RL (1,[(1,0,4),(1,3,4),(0,6,0)]))) (RN (RL (3,[(2,3,4),(0,5,0)])) (RL (5,[(3,3,4)]))))) (RN (RN (RN (RN (RL (3,[(1,3,4),(2,5,2)])) (RL (1,[(3,3,4),(3,5,1)]))) (RL (8,[(0,1,3),(3,5,2)]))) (RN (RL (2,[(0,2,3)])) (RL (5,[(3,3,4),(1,5,1)])))) (RN (RN (RL (1,[(0,0,1),(0,0,3),(1,6,4)])) (RL (5,[(1,1,4)]))) (RN (RL (24,[])) (RL (8,[(2,3,4),(3,5,2)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (1,[(1,2,3)])) (RL (2,[(3,3,4)]))) (RL (1,[(0,0,1),(2,0,4),(3,6,3)]))) (RN (RL (3,[(2,0,4),(1,3,4)])) (RL (1,[(2,1,4),(2,0,4)])))) (RN (RN (RL (3,[(3,3,4)])) (RL (0,[(0,0,2)]))) (RN (RL (3,[(2,0,4),(1,5,3)])) (RL (7,[(0,1,3)]))))) (RN (RN (RN (RN (RL (11,[(0,0,3)])) (RL (2,[(3,0,3),(0,2,3)]))) (RL (1,[(0,0,1),(3,5,4)]))) (RN (RL (3,[(0,0,1)])) (RL (1,[(3,2,3),(3,5,0)])))) (RN (RN (RL (22,[])) (RL (1,[(3,3,4)]))) (RN (RL (29,[])) (RL (12,[(2,3,4),(0,0,3)])))))) (RN (RN (RN (RN (RN (RL (7,[(0,0,3)])) (RL (1,[(2,1,3),(3,5,0),(1,6,4)]))) (RL (3,[(0,0,1),(0,3,4),(3,6,0)]))) (RN (RL (1,[(2,1,3)])) (RL (8,[(1,2,4),(0,5,0)])))) (RN (RN (RL (1,[(0,0,3),(3,5,1)])) (RL (3,[(3,3,4),(1,3,4)]))) (RN (RL (3,[(2,3,4),(0,0,3)])) (RL (8,[(0,0,4),(1,2,3)]))))) (RN (RN (RN (RN (RL (1,[(2,3,4),(0,0,2)])) (RL (1,[(3,3,4),(3,5,0)]))) (RL (8,[(0,0,1)]))) (RN (RL (1,[(3,2,4),(0,0,3),(1,5,6)])) (RL (8,[(2,2,4),(1,5,3)])))) (RN (RN (RL (0,[(0,0,4)])) (RL (1,[(2,0,4),(3,2,3),(3,6,0)]))) (RN (RL (0,[(2,0,1)])) (RL (1,[(2,2,4),(3,5,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (1,[(0,0,2),(3,5,3),(1,6,4)])) (RL (1,[(0,1,3),(1,5,4),(0,0,6)]))) (RL (1,[(1,3,4),(3,1,4),(3,6,0)]))) (RN (RL (1,[(0,0,3),(3,5,4)])) (RL (5,[(1,3,4),(1,5,1)])))) (RN (RN (RL (0,[(0,0,1)])) (RL (0,[(2,0,2)]))) (RN (RL (12,[(2,0,4)])) (RL (14,[(0,0,1),(0,2,3)]))))) (RN (RN (RN (RN (RL (5,[(0,3,4)])) (RL (1,[(1,3,4),(0,5,1)]))) (RL (1,[(3,3,4),(0,0,1),(3,5,6)]))) (RN (RL (8,[(0,0,1),(0,1,2)])) (RL (5,[(3,1,3),(1,5,4)])))) (RN (RN (RL (3,[(2,3,4),(2,0,3)])) (RL (1,[(2,0,4),(1,2,3),(3,5,6)]))) (RN (RL (8,[(2,1,2)])) (RL (7,[(0,2,3)])))))) (RN (RN (RN (RN (RN (RL (0,[(2,1,2)])) (RL (1,[(0,3,4),(3,5,0),(3,6,1)]))) (RL (12,[(0,0,1)]))) (RN (RL (3,[(2,3,4),(0,0,1),(1,5,6)])) (RL (5,[(0,1,4),(1,5,3)])))) (RN (RN (RL (2,[(0,3,4)])) (RL (14,[(0,0,1)]))) (RN (RL (5,[(2,0,3),(1,5,4)])) (RL (1,[(0,2,4),(3,5,3)]))))) (RN (RN (RN (RN (RL (12,[])) (RL (1,[(2,1,4),(1,5,2)]))) (RL (7,[(0,1,2)]))) (RN (RL (8,[(0,1,2),(2,2,3)])) (RL (5,[(3,1,3),(3,5,4)])))) (RN (RN (RL (3,[(0,0,1),(1,3,4)])) (RL (1,[(2,0,4),(2,1,3),(1,5,6)]))) (RN (RL (5,[(0,0,4),(2,0,4)])) (RL (1,[(3,2,4),(0,1,3),(1,5,6)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (2,[])) (RL (2,[(3,3,4),(1,5,0)]))) (RL (7,[(0,0,1)]))) (RN (RL (3,[(0,0,4),(1,3,4)])) (RL (5,[(2,3,4)])))) (RN (RN (RN (RL (3,[(1,3,4),(1,5,2)])) (RL (1,[(2,1,4),(3,5,3),(2,0,6)]))) (RL (31,[]))) (RN (RL (2,[(0,0,3),(1,5,4)])) (RL (1,[(2,1,2)]))))) (RN (RN (RN (RN (RL (3,[(3,2,4)])) (RL (5,[(0,3,4),(0,5,0)]))) (RL (1,[(0,0,1),(3,5,3)]))) (RN (RL (14,[(3,0,1)])) (RL (1,[(2,2,3),(3,5,4)])))) (RN (RN (RL (5,[(2,0,4),(0,5,3)])) (RL (1,[(1,3,4),(2,0,4),(3,6,3)]))) (RN (RL (1,[(0,3,4),(3,5,0)])) (RL (1,[(0,1,3),(1,2,4),(3,5,6)])))))) (RN (RN (RN (RN (RN (RL (1,[(0,0,2),(1,5,4)])) (RL (1,[(2,3,4),(0,1,3)]))) (RL (1,[(0,0,1),(1,5,3)]))) (RN (RL (14,[(2,0,1),(3,4,3)])) (RL (5,[(2,3,4),(1,5,1)])))) (RN (RN (RL (1,[(0,1,3),(3,5,0)])) (RL (8,[(2,1,3)]))) (RN (RL (4,[(3,0,1)])) (RL (1,[(0,1,2),(1,3,4),(3,5,6)]))))) (RN (RN (RN (RN (RL (8,[(0,2,3),(3,5,1)])) (RL (1,[(2,1,4),(2,5,3)]))) (RL (12,[(3,3,4)]))) (RN (RL (12,[(2,3,4),(0,1,3)])) (RL (2,[(3,0,1)])))) (RN (RN (RL (2,[(1,0,4)])) (RL (1,[(2,0,4),(3,2,3)]))) (RN (RL (3,[(1,0,4),(3,5,3)])) (RL (1,[(2,1,4),(1,2,4),(0,6,1)]))))))) (RN (RN (RN (RN (RN (RN (RL (6,[(1,1,2)])) (RL (1,[(0,1,3),(1,5,4)]))) (RL (14,[(0,1,3)]))) (RN (RL (1,[(0,1,4),(0,0,3),(1,6,4)])) (RL (1,[(1,2,3),(0,5,0),(1,6,4)])))) (RN (RN (RL (17,[])) (RL (12,[(2,1,4)]))) (RN (RL (3,[(2,0,4)])) (RL (7,[(0,1,3),(0,1,4)]))))) (RN (RN (RN (RN (RL (3,[(1,2,4),(3,5,3)])) (RL (1,[(1,3,4),(2,1,4),(3,6,3)]))) (RL (12,[(2,3,4)]))) (RN (RL (1,[(2,3,4),(0,0,3),(0,0,1)])) (RL (5,[(1,1,4),(0,5,3)])))) (RN (RN (RL (3,[(2,0,3),(1,3,4)])) (RL (3,[(2,0,4),(0,0,4)]))) (RN (RL (1,[(2,3,4),(2,0,3)])) (RL (8,[(2,2,3),(1,3,4)])))))) (RN (RN (RN (RN (RN (RL (9,[])) (RL (1,[(0,3,4),(3,5,0),(0,6,1)]))) (RL (8,[(0,0,1),(0,2,3),(3,6,1)]))) (RN (RL (14,[(2,0,1)])) (RL (5,[(0,3,4),(1,5,1)])))) (RN (RN (RL (14,[(0,0,3)])) (RL (1,[(2,0,4),(2,5,3)]))) (RN (RL (1,[(2,1,4),(3,5,3)])) (RL (8,[(0,0,4),(3,2,3)]))))) (RN (RN (RN (RN (RL (3,[(1,3,4)])) (RL (1,[(0,1,4),(3,5,0)]))) (RL (1,[(0,0,4),(3,5,1)]))) (RN (RL (1,[(2,3,4),(0,0,3)])) (RL (5,[(0,3,4),(0,5,1)])))) (RN (RN (RL (14,[(1,0,1)])) (RL (1,[(2,0,4),(0,1,3),(2,5,6)]))) (RN (RL (1,[(2,0,4),(0,5,1)])) (RL (1,[(3,2,4),(3,5,1)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (3,[(0,0,3),(1,3,4)]))) (RL (30,[]))) (RN (RL (1,[(0,1,4),(1,5,3)])) (RL (1,[(0,2,3)])))) (RN (RN (RL (8,[(3,2,3)])) (RL (2,[(0,0,4)]))) (RN (RL (1,[(2,1,4),(0,0,3),(1,5,6)])) (RL (5,[(0,3,4),(1,1,4)]))))) (RN (RN (RN (RN (RL (1,[(2,3,4),(3,2,4),(0,0,2)])) (RL (1,[(1,3,4),(0,5,0),(3,6,1)]))) (RL (1,[(3,0,3),(0,0,1)]))) (RN (RL (1,[(0,0,3),(0,0,1)])) (RL (1,[(3,2,3),(3,5,0),(1,6,4)])))) (RN (RN (RL (1,[(2,1,4),(1,5,3)])) (RL (1,[(1,2,3),(2,0,4),(1,6,3)]))) (RN (RL (2,[(3,0,4),(0,2,3)])) (RL (1,[(2,3,4),(1,2,4)])))))) (RN (RN (RN (RN (RN (RL (6,[(0,1,2),(3,4,0)])) (RL (1,[(2,3,4),(2,1,3)]))) (RL (5,[(0,3,4),(3,5,0)]))) (RN (RL (1,[(2,0,4),(0,5,3),(3,6,1)])) (RL (1,[(1,2,3),(2,5,4)])))) (RN (RN (RL (5,[(0,0,3),(1,5,4)])) (RL (1,[(2,0,4),(1,5,3)]))) (RN (RL (5,[(1,3,4),(3,5,0)])) (RL (1,[(3,3,4),(0,1,2),(1,5,6)]))))) (RN (RN (RN (RN (RL (8,[(1,2,3)])) (RL (8,[(3,2,3),(3,5,1)]))) (RL (1,[(0,0,4),(3,5,3)]))) (RN (RL (1,[(0,0,3),(3,2,4)])) (RL (8,[(2,2,4)])))) (RN (RN (RL (0,[(0,0,4),(0,3,4)])) (RL (2,[(3,0,4),(3,0,1)]))) (RN (RL (1,[(2,1,4),(2,0,3)])) (RL (1,[(3,2,4),(3,5,0)]))))))) (RN (RN (RN (RN (RN (RN (RL (0,[(1,1,2)])) (RL (1,[(0,1,3),(1,3,4)]))) (RL (7,[(0,0,1),(0,1,4)]))) (RN (RL (1,[(0,0,3),(1,3,4)])) (RL (2,[(1,0,3)])))) (RN (RN (RL (19,[])) (RL (1,[(2,0,4),(1,2,4),(0,6,0)]))) (RN (RL (1,[(2,0,3)])) (RL (1,[(0,1,2),(0,3,4)]))))) (RN (RN (RN (RN (RL (0,[(0,1,2),(3,5,0)])) (RL (1,[(1,3,4),(0,5,1),(2,0,6)]))) (RL (24,[(3,2,3)]))) (RN (RL (1,[(0,0,3),(1,2,4)])) (RL (1,[(3,2,3),(3,5,1),(2,6,4)])))) (RN (RN (RL (12,[(0,1,3)])) (RL (1,[(2,0,4),(3,2,3),(1,5,6)]))) (RN (RL (3,[(2,0,4),(3,5,3)])) (RL (18,[(0,0,2)])))))) (RN (RN (RN (RN (RN (RL (6,[(2,1,2)])) (RL (1,[(0,3,4),(3,5,1),(3,6,0)]))) (RL (8,[(0,0,1),(0,2,3)]))) (RN (RL (14,[(2,0,1),(0,2,3),(1,4,5)])) (RL (1,[(2,1,4),(1,2,3),(3,5,6)])))) (RN (RN (RL (3,[(2,0,3)])) (RL (1,[(2,0,4),(3,5,3),(3,6,1)]))) (RN (RL (1,[(2,0,3),(1,5,4)])) (RL (1,[(1,2,4)]))))) (RN (RN (RN (RN (RL (3,[(2,3,4)])) (RL (2,[(3,0,3),(1,5,1)]))) (RL (12,[(0,0,3)]))) (RN (RL (0,[(0,2,4)])) (RL (1,[(2,1,4),(3,2,3)])))) (RN (RN (RL (8,[(0,1,2),(1,5,3)])) (RL (12,[(2,0,3)]))) (RN (RL (14,[(3,1,3)])) (RL (1,[(3,2,4),(0,1,3)])))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (1,[(2,0,2)])) (RL (8,[(2,3,4)]))) (RL (5,[(2,0,4)]))) (RN (RL (4,[(0,1,3)])) (RL (1,[(2,3,4),(2,0,4)])))) (RN (RN (RN (RL (1,[(1,2,3),(3,5,4)])) (RL (5,[(3,3,4),(2,3,4)]))) (RL (5,[(0,0,4),(1,5,3)]))) (RN (RL (3,[(0,0,4),(1,5,3)])) (RL (1,[(0,1,2)]))))) (RN (RN (RN (RN (RL (1,[(0,0,2)])) (RL (7,[(2,0,1),(0,1,4)]))) (RL (1,[(0,0,1),(1,3,4)]))) (RN (RL (14,[(2,0,1),(0,2,3)])) (RL (1,[(2,2,3),(1,5,4)])))) (RN (RN (RL (3,[(2,0,3),(1,5,4)])) (RL (14,[(0,0,1),(1,0,1)]))) (RN (RL (1,[(0,3,4)])) (RL (1,[(0,1,3),(3,5,2)])))))) (RN (RN (RN (RN (RN (RL (8,[])) (RL (1,[(2,3,4),(3,5,1)]))) (RL (12,[(0,3,4)]))) (RN (RL (3,[(2,3,4),(3,5,0)])) (RL (1,[(2,2,4),(0,5,1)])))) (RN (RN (RL (1,[(0,0,3)])) (RL (1,[(2,0,4),(3,5,3)]))) (RN (RL (5,[(2,0,4),(2,0,3)])) (RL (1,[(0,1,2),(1,3,4)]))))) (RN (RN (RN (RN (RL (2,[(3,0,4)])) (RL (1,[(2,1,4),(0,5,3)]))) (RL (1,[(0,0,1),(3,3,4)]))) (RN (RL (4,[(1,2,4)])) (RL (2,[(0,1,3),(0,2,3)])))) (RN (RN (RL (4,[(0,0,1)])) (RL (7,[(2,2,3)]))) (RN (RL (3,[(0,3,4),(3,5,0)])) (RL (1,[(2,1,4),(1,2,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (3,[(3,2,3),(1,5,4)])) (RL (1,[(0,1,3),(1,5,2)]))) (RL (1,[(2,0,4),(0,0,1)]))) (RN (RL (1,[(0,0,3),(1,5,4),(0,1,6)])) (RL (12,[(1,1,4)])))) (RN (RN (RL (16,[])) (RL (7,[(1,0,3)]))) (RN (RL (27,[])) (RL (8,[(0,0,4),(0,2,3),(3,6,1)]))))) (RN (RN (RN (RN (RL (1,[(0,0,2),(0,3,4),(1,5,6)])) (RL (5,[(0,3,4),(1,3,4)]))) (RL (8,[(0,0,1),(1,2,3)]))) (RN (RL (8,[(0,1,2),(0,0,1),(1,2,3)])) (RL (5,[(1,1,4),(3,5,3)])))) (RN (RN (RL (2,[(2,3,4)])) (RL (3,[(2,3,4),(0,0,4)]))) (RN (RL (11,[(0,1,2)])) (RL (12,[(2,3,4),(0,0,2)])))))) (RN (RN (RN (RN (RN (RL (0,[(3,1,2)])) (RL (7,[(3,0,3)]))) (RL (1,[(0,0,1),(0,3,4),(3,6,0)]))) (RN (RL (1,[(2,0,4),(0,5,3)])) (RL (1,[(2,1,4),(3,5,2)])))) (RN (RN (RL (5,[(0,0,3)])) (RL (1,[(2,0,4),(3,0,4)]))) (RN (RL (28,[])) (RL (14,[(3,0,1),(0,2,3)]))))) (RN (RN (RN (RN (RL (1,[(0,0,2),(1,3,4),(3,5,6)])) (RL (1,[(0,1,4)]))) (RL (1,[(0,0,4)]))) (RN (RL (8,[(0,1,2),(1,2,3)])) (RL (5,[(0,1,4),(3,5,3)])))) (RN (RN (RL (1,[(0,0,3),(1,5,4)])) (RL (1,[(2,0,4),(0,1,3),(1,5,6)]))) (RN (RL (1,[(0,0,1)])) (RL (1,[(3,2,4)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (1,[(0,0,2),(3,5,3)])) (RL (5,[(2,0,3),(1,3,4)]))) (RL (5,[(2,0,4),(1,0,3)]))) (RN (RL (2,[(3,0,3),(1,0,4)])) (RL (1,[(3,2,3)])))) (RN (RN (RL (1,[(0,0,2),(3,3,4)])) (RL (12,[(0,1,4)]))) (RN (RL (1,[(1,3,4),(3,5,1)])) (RL (1,[(2,3,4),(0,1,2),(1,6,4)]))))) (RN (RN (RN (RN (RL (3,[(2,3,4),(3,2,4)])) (RL (8,[(0,2,3),(3,5,0)]))) (RL (5,[(1,3,4),(0,5,0)]))) (RN (RL (7,[(0,1,4)])) (RL (3,[(1,2,4),(0,5,3)])))) (RN (RN (RL (3,[(1,3,4),(3,5,0)])) (RL (1,[(2,0,4),(1,0,3)]))) (RN (RL (1,[(2,0,4),(2,0,3)])) (RL (1,[(0,3,4),(1,2,4)])))))) (RN (RN (RN (RN (RN (RL (3,[(0,3,4),(1,2,4)])) (RL (1,[(2,1,3),(1,5,4)]))) (RL (8,[(0,0,1),(0,2,3),(2,5,6)]))) (RN (RL (26,[(2,1,2)])) (RL (1,[(2,3,4)])))) (RN (RN (RL (3,[(0,0,3),(1,5,4)])) (RL (7,[(1,0,2)]))) (RN (RL (1,[(2,0,3),(3,5,1)])) (RL (8,[(2,2,3),(0,0,4)]))))) (RN (RN (RN (RN (RL (2,[(0,1,4)])) (RL (1,[(3,3,4),(3,5,0),(3,6,1)]))) (RL (1,[(2,0,4)]))) (RN (RL (4,[(2,2,4)])) (RL (1,[(2,1,4),(3,2,3),(1,6,4)])))) (RN (RN (RL (8,[(0,0,1),(0,1,2),(1,6,3)])) (RL (1,[(2,0,4),(3,2,3),(1,6,4)]))) (RN (RL (12,[(2,1,3)])) (RL (1,[(2,2,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (7,[])) (RL (1,[(0,1,3),(3,5,4)]))) (RL (1,[(2,3,4),(3,1,4),(3,6,0)]))) (RN (RL (1,[(0,0,3),(0,0,1),(1,3,4)])) (RL (5,[(1,3,4),(2,5,1)])))) (RN (RN (RL (1,[(0,0,3),(1,5,2)])) (RL (1,[(1,2,4),(0,5,0)]))) (RN (RL (0,[(3,2,4)])) (RL (8,[(0,0,4),(0,2,3),(1,5,6)]))))) (RN (RN (RN (RN (RL (3,[(0,3,4)])) (RL (1,[(2,0,1),(3,5,3)]))) (RL (5,[(3,3,4),(3,5,0)]))) (RN (RL (2,[(1,0,1)])) (RL (5,[(2,1,4),(3,5,3)])))) (RN (RN (RL (15,[(2,0,2)])) (RL (1,[(2,0,4),(1,2,3)]))) (RN (RL (2,[(3,0,3)])) (RL (8,[(1,3,4)])))))) (RN (RN (RN (RN (RN (RL (1,[(0,3,4),(0,0,2),(1,6,4)])) (RL (1,[(2,0,1),(1,5,3)]))) (RL (1,[(2,3,4),(0,0,1)]))) (RN (RL (5,[(2,0,4),(0,5,3),(1,6,2)])) (RL (5,[(2,1,3),(0,5,4)])))) (RN (RN (RL (5,[(0,0,3),(1,3,4)])) (RL (7,[(3,0,2)]))) (RN (RL (5,[(2,0,3)])) (RL (1,[(0,2,4)]))))) (RN (RN (RN (RN (RL (11,[])) (RL (1,[(2,1,4),(2,5,2)]))) (RL (1,[(2,0,4),(0,1,3)]))) (RN (RL (8,[(0,1,2)])) (RL (2,[(3,0,3),(3,5,1)])))) (RN (RN (RL (2,[(0,2,3),(1,0,4)])) (RL (0,[(3,1,4)]))) (RN (RL (5,[(0,0,4),(1,0,4)])) (RL (5,[(3,1,4),(1,5,3)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (3,[(3,2,3)])) (RL (1,[(0,1,3),(3,5,0),(1,6,4)]))) (RL (5,[(2,0,4),(1,5,3)]))) (RN (RL (2,[(0,0,3),(1,0,4)])) (RL (1,[(2,1,4),(0,5,0)])))) (RN (RN (RN (RL (1,[(3,3,4),(0,0,2),(1,5,6)])) (RL (1,[(2,1,4)]))) (RL (1,[(0,0,4),(0,1,3)]))) (RN (RL (1,[(0,0,3),(0,1,4),(1,5,6)])) (RL (1,[(0,1,2),(1,5,4)]))))) (RN (RN (RN (RN (RL (1,[(3,2,4),(0,0,2)])) (RL (1,[(0,3,4),(3,5,1)]))) (RL (1,[(0,0,1),(1,3,4),(0,5,6)]))) (RN (RL (5,[(0,0,3),(3,5,4)])) (RL (1,[(2,2,3)])))) (RN (RN (RL (1,[(0,0,3),(3,5,1),(1,6,4)])) (RL (3,[(0,3,4),(0,0,1)]))) (RN (RL (17,[(3,0,2)])) (RL (5,[(1,1,4),(2,5,3)])))))) (RN (RN (RN (RN (RN (RL (3,[(1,2,4)])) (RL (1,[(2,1,3),(3,5,0)]))) (RL (1,[(0,0,1),(0,3,4),(2,5,6)]))) (RN (RL (3,[(0,0,4),(0,5,3)])) (RL (1,[(1,2,3),(0,5,1),(2,6,4)])))) (RN (RN (RL (1,[(0,1,3),(0,5,0)])) (RL (12,[(2,1,4),(1,5,3)]))) (RN (RL (5,[(2,3,4),(2,0,3)])) (RL (1,[(1,3,4)]))))) (RN (RN (RN (RN (RL (1,[(0,0,2),(0,3,4)])) (RL (1,[(2,3,4),(2,1,4)]))) (RL (8,[(0,0,1),(3,2,3)]))) (RN (RL (2,[(2,0,1),(1,5,4)])) (RL (1,[(3,2,3),(1,5,4)])))) (RN (RN (RL (24,[(1,2,3)])) (RL (5,[(3,1,3)]))) (RN (RL (5,[(2,0,3),(3,5,4)])) (RL (1,[(1,2,4),(0,5,1)]))))))) (RN (RN (RN (RN (RN (RN (RL (7,[(0,0,3),(3,5,2)])) (RL (1,[(0,0,4),(1,5,3)]))) (RL (1,[(2,0,4),(3,5,1),(0,0,1)]))) (RN (RL (3,[(1,3,4),(2,5,0)])) (RL (1,[(1,2,3),(0,5,1)])))) (RN (RN (RL (18,[])) (RL (1,[(2,0,4),(1,5,2)]))) (RN (RL (1,[(2,1,4),(0,0,3)])) (RL (1,[(0,1,2),(0,3,4),(1,5,6)]))))) (RN (RN (RN (RN (RL (8,[(0,2,3)])) (RL (1,[(2,1,4),(1,3,4)]))) (RL (8,[(2,2,3),(0,0,1)]))) (RN (RL (8,[(0,1,2),(0,0,1),(2,2,3)])) (RL (1,[(3,2,3),(3,5,1),(1,6,4)])))) (RN (RN (RL (7,[(1,1,2)])) (RL (7,[(1,2,3)]))) (RN (RL (8,[(2,2,3),(2,1,2)])) (RL (1,[(1,2,4),(0,5,3)])))))) (RN (RN (RN (RN (RN (RL (3,[(2,3,4),(1,2,4)])) (RL (8,[(0,2,3),(3,5,1),(0,6,0)]))) (RL (0,[(0,3,4),(0,1,2),(3,6,0)]))) (RN (RL (0,[(0,3,4)])) (RL (5,[(0,3,4),(2,5,1)])))) (RN (RN (RL (1,[(1,3,4),(0,1,3),(3,6,0)])) (RL (12,[(2,1,4),(3,5,3)]))) (RN (RL (1,[(2,0,3),(3,5,1),(2,6,4)])) (RL (8,[(0,0,4)]))))) (RN (RN (RN (RN (RL (1,[(0,0,2),(1,3,4)])) (RL (1,[(0,1,4),(3,5,3)]))) (RL (5,[(0,0,4)]))) (RN (RL (5,[(2,3,4),(0,0,3)])) (RL (1,[(2,1,4),(3,2,3),(1,5,6)])))) (RN (RN (RL (15,[(1,0,2)])) (RL (1,[(2,0,4),(0,1,3),(3,6,0)]))) (RN (RL (1,[(2,1,4),(3,5,0)])) (RL (8,[(2,3,4),(3,5,0)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (5,[])) (RL (1,[(2,3,4),(0,1,3),(3,6,0)]))) (RL (15,[(0,0,2)]))) (RN (RL (3,[(3,0,3)])) (RL (1,[(0,2,3),(1,5,4)])))) (RN (RN (RL (14,[])) (RL (8,[(0,1,3)]))) (RN (RL (3,[(3,3,4),(3,5,0)])) (RL (5,[(2,3,4),(1,1,4)]))))) (RN (RN (RN (RN (RL (3,[(0,3,4),(1,5,2)])) (RL (8,[(1,2,3),(0,5,1)]))) (RL (8,[(0,0,1),(1,2,3),(0,6,1)]))) (RN (RL (3,[(3,3,4),(0,0,1)])) (RL (33,[])))) (RN (RN (RL (1,[(0,0,3),(3,5,1),(2,6,4)])) (RL (1,[(2,0,4),(0,5,1),(3,6,0)]))) (RN (RL (8,[(2,1,3),(2,1,2)])) (RL (8,[(0,2,3),(1,3,4)])))))) (RN (RN (RN (RN (RN (RL (9,[(3,0,4)])) (RL (1,[(0,3,4),(3,5,0),(0,6,2)]))) (RL (1,[(0,0,1),(0,3,4)]))) (RN (RL (8,[(0,0,1),(2,1,3),(0,6,2)])) (RL (8,[(1,2,4),(2,5,3)])))) (RN (RN (RL (1,[(0,1,3),(0,5,0),(1,6,4)])) (RL (1,[(1,3,4),(0,5,0)]))) (RN (RL (1,[(2,0,3),(3,5,1),(1,6,4)])) (RL (1,[(0,1,2),(3,3,4)]))))) (RN (RN (RN (RN (RL (5,[(1,3,4)])) (RL (5,[(2,0,3),(0,5,4)]))) (RL (5,[(0,0,4),(3,5,3)]))) (RN (RL (2,[(2,0,1)])) (RL (5,[(1,1,3),(3,5,4)])))) (RN (RN (RL (4,[(0,0,1),(0,1,3)])) (RL (1,[(2,0,4),(1,2,4)]))) (RN (RL (1,[])) (RL (1,[(3,2,4),(3,5,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (3,[(3,2,3),(3,3,4)])) (RL (1,[(2,3,4),(0,5,1),(3,6,0)]))) (RL (13,[(0,1,2)]))) (RN (RL (25,[])) (RL (1,[(1,2,3),(0,5,1),(1,6,4)])))) (RN (RN (RL (7,[(0,0,2)])) (RL (1,[(2,0,4),(2,5,2)]))) (RN (RL (7,[(1,0,1)])) (RL (1,[(2,3,4),(0,1,2)]))))) (RN (RN (RN (RN (RL (13,[])) (RL (1,[(2,3,4),(3,5,0),(3,6,1)]))) (RL (8,[(0,0,1),(3,2,3),(3,6,1)]))) (RN (RL (1,[(0,0,3),(1,2,4),(3,5,6)])) (RL (2,[(0,1,3)])))) (RN (RN (RL (23,[])) (RL (1,[(0,3,4),(2,5,2)]))) (RN (RL (1,[(2,3,4),(0,5,1)])) (RL (8,[(1,3,4),(0,5,0)])))))) (RN (RN (RN (RN (RN (RL (10,[])) (RL (7,[(2,0,1)]))) (RL (12,[(0,0,1),(0,0,2)]))) (RN (RL (8,[(2,1,3),(0,5,2)])) (RL (5,[(1,1,3),(0,5,4)])))) (RN (RN (RL (14,[(3,0,3)])) (RL (3,[(1,0,4)]))) (RN (RL (8,[(2,1,2),(1,5,3)])) (RL (34,[]))))) (RN (RN (RN (RN (RL (8,[(2,2,3)])) (RL (1,[(2,1,4),(0,5,3),(1,6,2)]))) (RL (0,[(0,1,4)]))) (RN (RL (12,[(0,0,4)])) (RL (1,[(0,1,2),(3,5,3)])))) (RN (RN (RL (14,[(0,2,3),(1,0,1)])) (RL (1,[(2,0,4),(2,1,3)]))) (RN (RL (1,[(2,0,4),(3,5,1)])) (RL (1,[(2,3,4),(3,2,4)])))))))))))
def stop_t : Tabs := (580,136,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RN (RL (6,7)) (RL (22,2))) (RL (19,50))) (RN (RL (53,61)) (RL (5,17)))) (RN (RN (RL (6,2)) (RL (6,28))) (RN (RL (5,0)) (RL (12,30))))) (RN (RN (RN (RL (32,0)) (RL (48,24))) (RN (RL (21,17)) (RL (31,30)))) (RN (RN (RL (5,1)) (RL (14,28))) (RN (RL (13,7)) (RL (14,34)))))) (RN (RN (RN (RN (RN (RL (19,3)) (RL (36,28))) (RL (14,38))) (RN (RL (14,46)) (RL (13,61)))) (RN (RN (RL (13,15)) (RL (36,60))) (RN (RL (52,54)) (RL (13,3))))) (RN (RN (RN (RL (12,28)) (RL (48,18))) (RN (RL (44,60)) (RL (37,39)))) (RN (RN (RL (57,61)) (RL (31,61))) (RN (RL (19,1)) (RL (20,17))))))) (RN (RN (RN (RN (RN (RN (RL (22,30)) (RL (22,55))) (RL (40,42))) (RN (RL (6,34)) (RL (6,18)))) (RN (RN (RL (23,7)) (RL (23,54))) (RN (RL (49,17)) (RL (12,60))))) (RN (RN (RN (RL (51,55)) (RL (23,50))) (RN (RL (22,18)) (RL (32,38)))) (RN (RN (RL (29,61)) (RL (22,38))) (RN (RL (33,35)) (RL (19,16)))))) (RN (RN (RN (RN (RN (RL (4,0)) (RL (40,60))) (RL (25,1))) (RN (RL (48,50)) (RL (21,1)))) (RN (RN (RL (33,1)) (RL (5,28))) (RN (RL (25,61)) (RL (14,10))))) (RN (RN (RN (RL (40,56)) (RL (4,7))) (RN (RL (6,30)) (RL (51,54)))) (RN (RN (RL (4,28)) (RL (4,2))) (RN (RL (32,2)) (RL (21,28)))))))) (RN (RN (RN (RN (RN (RN (RN (RL (32,34)) (RL (22,34))) (RL (31,63))) (RN (RL (22,54)) (RL (6,0)))) (RN (RN (RL (20,28)) (RL (6,54))) (RN (RL (48,16)) (RL (12,46))))) (RN (RN (RN (RL (5,7)) (RL (4,38))) (RN (RL (19,2)) (RL (32,8)))) (RN (RN (RL (23,55)) (RL (19,26))) (RN (RL (13,28)) (RL (19,0)))))) (RN (RN (RN (RN (RN (RL (25,17)) (RL (37,61))) (RL (19,35))) (RN (RL (19,55)) (RL (14,7)))) (RN (RN (RL (29,28)) (RL (53,55))) (RN (RL (51,34)) (RL (13,11))))) (RN (RN (RN (RL (25,24)) (RL (59,63))) (RN (RL (45,61)) (RL (41,61)))) (RN (RN (RL (57,56)) (RL (32,24))) (RN (RL (22,28)) (RL (20,18))))))) (RN (RN (RN (RN (RN (RN (RL (6,38)) (RL (25,56))) (RL (13,9))) (RN (RL (20,16)) (RL (12,9)))) (RN (RN (RL (51,35)) (RL (32,1))) (RN (RL (52,60)) (RL (13,0))))) (RN (RN (RN (RL (51,50)) (RL (33,3))) (RN (RL (25,9)) (RL (33,0)))) (RN (RN (RL (12,8)) (RL (22,50))) (RN (RL (6,39)) (RL (20,0)))))) (RN (RN (RN (RN (RN (RL (19,17)) (RL (49,16))) (RL (36,0))) (RN (RL (14,30)) (RL (25,26)))) (RN (RN (RL (19,18)) (RL (5,39))) (RN (RL (40,8)) (RL (14,15))))) (RN (RN (RN (RL (48,56)) (RL (4,16))) (RN (RL (32,56)) (RL (4,34)))) (RN (RN (RL (36,38)) (RL (5,3))) (RN (RL (4,1)) (RL (21,61))))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def stop_D5 : BTree StP := BL []
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := levelEmpty
noncomputable def stop_G6x0 : List StP := [([w2,w53,w67,w80,w91,w116],[42,8,31,7,4,10,51,1,29,19,14,48,47,6,54,2,49,87,26,11,256,288,144,255,257]),([w6,w48,w53,w67,w91,w116],[47,1,33,42,8,17,29,9,10,19,2,35,54,246,308,256,305]),([w53,w67,w78,w95,w108,w116,w125],[10,18,1,24,13,4,8,41,49,22,90,42,75,107,57,74,102,58,26,7,69,116,91,9,399]),([w53,w67,w78,w80,w91,w116],[47,4,32,48,8,14,19,51,1,7,399,400,256]),([w4,w6,w53,w67,w80,w91,w116],[5,2,31,10,6,1,19,54,11,9,84,7,4,61,81,72,94,256]),([w18,w53,w67,w80,w91,w116],[1,5,2,7,31,4,51,6,10,41,8,19,17,47,42,94,419,407,415,255,420,289,397]),([w53,w58,w67,w80,w91,w116],[1,42,10,7,31,4,11,27,8,33,19,14,6,47,20,2,29,9,432,144,255,257,431,289]),([w49,w53,w67,w80,w91,w116],[1,54,2,7,31,4,27,6,10,19,30,41,47,9,8,17,440,407,255,144,303,431])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x0_ok : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
noncomputable def stop_G6x1 : List StP := [([w18,w67,w80,w95,w108,w120],[4,65,17,3,13,5,14,16,2,23,25,83,6,28,37,76,32,67,159,160,157]),([w53,w67,w80,w91,w116,w121],[10,14,7,31,11,54,48,26,1,8,27,47,2,29,19,252,256,254,255]),([w48,w53,w67,w80,w91,w116,w121],[42,8,31,10,33,19,26,7,11,1,54,81,88,256,278]),([w39,w48,w53,w67,w80,w91,w116],[42,10,31,2,7,48,54,19,1,26,49,87,122,90,81,256,257,278]),([w48,w53,w67,w91,w116,w125],[42,8,31,1,29,35,27,10,7,33,19,14,47,6,54,2,17,49,9,305,306,304,252,307]),([w4,w53,w67,w80,w91,w116,w125],[5,2,31,1,6,8,54,11,4,26,19,10,81,48,9,399,289]),([w59,w67,0xf0f0f0f05a5a5a5a,w95,w108,w116],[10,25,6,4,55,13,19,11,16,64,12,3,2,8,21,28,9,100,15,354])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x1_ok : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
noncomputable def stop_G6x2 : List StP := [([w16,w59,w67,w80,w91,w116],[8,41,6,51,4,47,5,1,10,48,2,17,42,19,408,414,407,413,292]),([w24,w59,w67,w95,w108,w116,w125],[1,10,18,14,35,8,7,41,6,26,75,57,112,31,121,130,9,399]),([w24,w59,w67,w80,w91,w116],[2,31,7,4,20,1,6,50,14,10,8,41,19,17,47,65,133,399,292]),([w16,w18,w67,w80,w91,w116],[10,7,31,4,51,5,1,6,2,41,8,19,17,47,94,676,159,407,256]),([w50,w59,w67,w80,w91,w116],[10,25,134,23,4,47,2,5,14,54,6,17,1,19,20,22,408,681,682,292])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x2_ok : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
noncomputable def stop_G6x3 : List StP := [([w59,w67,w80,0xff000000ffa0a0a0,w108,w116],[127,2,7,18,5,4,10,29,128,12,19,6,11,3,9,16,87,20,294,293,295]),([w18,w65,w67,w80,w91,w116],[24,3,34,43,71,23,5,2,1,10,48,25,12,61,19,20,420,594,595,408]),([w59,w67,w80,w89,w91,w116],[3,91,48,43,14,2,5,12,78,10,66,1,32,9,597,598]),([w59,w67,0xf0f0f0f00f0ff0f0,w95,w108,w116],[14,2,7,18,80,4,12,21,55,11,15,6,1,99,97,3,8,28,92,16,713])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x3_ok : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
noncomputable def stop_D6 : BTree StP := (BN (BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BL stop_G6x2)) (BL [])) (BL stop_G6x3))
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x0_ok) (LL stop_B stop_W stop_I5 stop_G6x1_ok)) (LL stop_B stop_W stop_I5 stop_G6x2_ok)) levelEmpty) (LL stop_B stop_W stop_I5 stop_G6x3_ok))
noncomputable def stop_G7x0 : List StP := [([w26,w40,w59,w67,w95,w108,w116],[24,3,16,13,38,17,5,22,4,11,8,25,32,28,6,29,12,78,15,9,67,27,153,148,151,152]),([0x7777777770707070,w59,w67,w80,w95,w108,w116],[24,3,11,5,26,22,13,6,8,32,4,30,35,16,15,147,194,190,193,179,148]),([0x8f8f8f8f88888888,w59,w67,w80,w95,w108,w116],[12,3,22,11,13,16,5,26,32,28,59,4,6,153,204,157,190,201]),([w2,w59,w67,w80,w91,w108,w116],[8,4,19,14,18,2,12,7,11,23,10,3,16,1,25,26,6,31,20,266,296,235,297,298,265,258,0]),([w6,w48,w59,w67,w91,w108,w116],[3,33,8,17,5,9,11,24,2,19,35,1,38,12,31,20,246,266,325,302,279,0]),([w6,w17,w59,w67,w91,w108,w116],[8,20,6,1,9,22,2,7,3,29,23,11,25,17,35,24,31,73,370,348,372,297,298,361]),([w4,w53,w67,w80,w95,w108,w116,w125],[2,6,1,13,12,8,11,18,4,15,58,26,5,131,10,57,35,7,69,9,385,280,405,186,0]),([w4,w53,w67,w80,w91,w116],[17,47,1,4,54,2,6,9,29,48,10,25,30,19,209,409,399,408,0]),([w37,w59,w67,w80,w91,w108,w116],[24,8,9,6,5,11,3,34,1,10,19,14,29,31,73,302,297,449,448,298,265]),([w59,w67,w78,w80,w91,w108,w116],[4,3,32,8,14,25,49,7,31,73,399,400,266,363,0]),([w59,w67,w80,w95,w108,w116,0xffffffff8a8a8a8a],[3,7,2,16,13,22,12,5,26,11,23,15,4,246,559,530,184,558]),([w59,w67,w79,w80,w91,w108,w116],[14,16,9,5,2,18,1,32,66,8,12,17,31,20,400,361,266,628]),([w59,w62,w67,w80,w91,w108,w116],[2,12,16,4,5,8,1,7,9,62,31,246,370,641]),([w18,w67,w80,w91,w108,w116],[14,2,7,4,1,16,10,23,3,5,25,17,6,31,302,415,187,367,266,159,465,0]),([w18,w59,w67,w80,w91,w108,w116],[2,7,4,18,5,10,6,23,16,62,19,31,492,415,187,465,302,159,266,408,367,597,0]),([w56,w59,w67,w80,w91,w108,w116],[8,20,6,4,22,1,7,11,23,2,3,24,31,73,370,697,665,297,298,265])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x0_ok : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
noncomputable def stop_G7x1 : List StP := [([0x5f5f5f5f4c4c4c4c,w59,w67,w80,w95,w108,w116],[3,17,4,40,24,5,55,313,168,211,312]),([w7,w59,w67,w80,w91,w108,w116],[17,3,16,14,2,1,20,10,9,29,19,12,39,31,246,544,321]),([w59,w67,w76,w80,w91,w108,w123],[3,17,14,4,6,1,52,9,63,7,5,77,38,27,19,31,400,625,302,624,623,321]),([w6,w59,w67,w80,w91,w108,w123],[3,6,24,4,5,9,1,19,14,63,77,55,31,246,626,627,302,321]),([w6,w33,w59,w67,w80,w91,w108],[30,8,16,1,5,9,27,10,7,63,38,29,62,31,246,370,649])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x1_ok : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
noncomputable def stop_G7x2 : List StP := [([w59,w67,w80,w95,w108,w116,0xffffffff70707070],[24,3,13,22,4,6,5,11,2,27,8,12,7,16,15,147,143,149,146,148]),([w53,w67,w80,w95,w108,w116,w121],[10,7,18,1,16,13,2,14,26,12,11,27,15,8,3,42,40,252,257,250,253,251,0]),([w48,w53,w67,w80,w95,w108,w116,w121],[8,18,24,13,10,33,7,26,15,12,11,1,57,88,215,250,278,0]),([w39,w48,w53,w67,w80,w95,w108,w116],[10,18,24,13,2,7,16,15,12,1,26,49,102,58,123,125,90,42,57,89,250,257,278,300,0]),([w48,w53,w67,w95,w108,w116,w125],[10,18,1,35,7,29,27,13,24,8,33,2,49,14,42,12,3,40,17,15,9,252,278,229,215,205,307,0]),([w48,w53,w67,w80,w91,w116],[4,47,1,17,42,8,33,10,26,9,19,6,54,2,209,309,256,305,0]),([w4,w17,w67,w80,w91,w108,w116],[2,6,20,12,4,1,22,7,30,3,9,49,83,25,108,17,31,73,370,354,368,363,369]),([w53,w59,w67,w76,w80,w91,w116],[47,32,17,9,8,6,85,42,5,11,35,400,407,423,305,256,422,0]),([w6,w53,w59,w67,w80,w91,w116],[47,48,8,5,1,9,10,19,2,11,42,20,38,246,436,407,305,256,0]),([w59,w67,w78,w95,w108,w116,w125],[13,32,18,14,5,4,8,11,12,68,6,3,34,41,29,69,9,399,216,484,490,143,491,0]),([w8,w59,w67,w80,w95,w104,w116],[8,36,18,1,30,15,6,5,20,4,17,21,39,23,44,25,46,3,28,42,19,37,163,394,499]),([w59,w67,w80,w95,w108,w116,0xffffffffa8a8a8a8],[3,7,2,16,13,14,5,12,21,11,15,8,4,260,531,251,184,530]),([w59,w67,w80,w95,w108,w116,0xffffffffa0a0aaaa],[14,2,7,18,13,11,26,19,12,8,16,23,21,15,3,4,238,669,223,251,137,197,184]),([w58,w59,w67,w80,w91,w108,w116],[10,11,33,26,5,7,3,9,14,2,19,6,1,31,20,354,688,261,264,265,0]),([w49,w59,w67,w80,w91,w108,w116],[2,7,4,27,18,20,30,10,6,19,25,12,3,17,9,31,321,438,703,302,610,265,304,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x2_ok : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
noncomputable def stop_G7x3 : List StP := [([w59,0xb3b3b3b3a0a0a0a0,w67,w80,w95,w108,w116],[17,3,4,13,16,24,10,19,30,29,8,15,260,317,216,316,318]),([w53,w59,w67,w80,w95,w107,w116],[27,11,18,8,13,28,39,21,6,4,9,42,3,40,16,280,252]),([w4,w6,w59,w67,w80,w91,w108,w116],[2,18,20,10,6,19,12,11,9,23,7,4,62,61,72,31,73,370,266,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x3_ok : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
noncomputable def stop_G7x4 : List StP := [([w39,w48,w59,w67,w80,w91,w108,w116],[10,18,5,2,24,7,16,12,20,33,19,26,1,25,64,62,61,31,266,258,279,0]),([w59,w67,w80,w91,w108,w116,w117],[22,2,7,29,12,5,18,10,23,16,11,19,1,62,31,20,357,361,297,360,298,362]),([w4,w17,w67,w78,w95,w108,w116],[32,12,13,4,18,68,5,7,3,21,9,37,1,75,111,17,28,365,354]),([0xaaaa0000a0a00000,w59,w67,w80,w95,w108,w116],[86,11,33,26,5,28,21,15,9,14,3,1,2,13,27,6,22,19,184,428,430,197,137,330,427,222,429,241]),([w49,w53,w67,w80,w95,w108,w116],[6,26,8,41,13,21,9,1,28,12,3,15,30,17,27,120,5,40,184,395,438,229,253,441,0]),([w0,w59,w67,w78,w95,w108,w116],[32,13,11,25,4,18,5,3,28,68,21,37,24,8,23,49,75,9,354,365,484,0]),([0x30303030babababa,w59,w67,w80,w95,w108,w116],[3,17,4,40,12,22,6,2,5,21,9,11,15,16,313,503,473,504]),([0x000000008a8a8a8a,w59,w67,w80,w95,w108,w116],[3,13,2,7,9,5,6,8,22,11,1,25,26,4,32,16,15,260,505,184,479,179]),([w4,w46,w67,w80,w95,w108,w116],[3,4,5,6,8,7,22,12,13,11,37,32,9,28,16,49,30,60,67,15,209,184,150,143,509]),([w4,w59,w67,w80,w95,w108,w119],[3,17,4,13,5,74,6,8,27,1,30,260,163,510,143,511]),([w59,w67,w80,w88,w91,w116],[4,3,48,14,2,7,5,12,26,78,20,10,53,209,541,321,465,537,233]),([0x555500005f5f0000,w59,w67,w80,w95,w108,w116],[10,25,33,4,1,14,27,11,19,3,2,46,6,21,28,9,13,20,354,238,687,137,197]),([0x0000aaaa0a0aaaaa,w59,w67,w80,w95,w108,w116],[10,25,6,5,23,13,37,11,3,22,2,12,1,16,15,184,351,695,197,137,337,353])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x4_ok : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
noncomputable def stop_G7x5 : List StP := [([w6,w33,w43,w59,w80,w95,w108],[16,15,30,5,38,8,27,7,76,107,79,173,167,175,174]),([w6,w33,w48,w59,w67,w95,w108],[3,5,33,38,24,13,30,7,9,29,10,56,27,28,63,15,1,19,21,246,318,216]),([w4,w53,w67,w78,w80,w95,w108,w116],[2,18,12,13,4,6,10,15,9,8,32,1,25,49,84,41,57,7,69,399,250,398,395]),([w4,w6,w53,w67,w80,w95,w108,w116],[2,6,1,13,12,10,18,15,11,9,8,58,84,7,4,5,136,57,72,106,250,406,385,184,186,0]),([w53,w58,w67,w80,w95,w108,w116],[10,7,18,9,1,2,11,4,13,15,6,42,33,3,40,252,433,184,253,0]),([w53,w59,w67,w80,w91,w116,w125],[31,2,4,27,5,11,8,6,1,47,20,35,7,48,9,252,305,434,147,424,407,422,0]),([w26,w53,w59,w67,w80,w91,w116],[2,31,7,48,4,20,10,1,17,47,11,9,38,439,407,444,153,305,424,0]),([w2,w59,w67,w81,w95,w108,w116],[10,7,6,4,13,11,55,19,16,64,2,25,12,3,68,21,28,15,9,1,26,100,354,476,186,477,0]),([w4,w59,w67,w78,w90,w95,w108,w116],[18,13,32,96,25,5,6,4,12,9,24,23,17,111,30,60,8,117,7,103,69,91,184,495]),([w4,w59,w67,w80,w91,w108,w116,w125],[2,18,20,8,11,6,5,12,4,1,26,60,62,31,16,9,399,367,354,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x5_ok : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
noncomputable def stop_G7x6 : List StP := [([w59,w67,w76,w80,w95,w108,w120],[65,3,13,22,5,17,26,9,2,52,6,25,28,56,76,32,67,66,45,4,35,161,157,163,139,158,162,0]),([w6,w59,w67,w80,w95,w108,w120],[65,3,22,5,13,16,26,38,2,9,29,7,66,32,67,10,55,56,167,163,164,166,139]),([w59,w67,w80,0xf8f8f8f888888888,w95,w108,w116],[3,14,26,11,13,5,2,28,52,9,109,22,1,6,161,176,178,157,177,179]),([w18,w43,w67,w80,w95,w108,w116],[4,17,3,13,14,5,6,2,23,25,22,1,104,10,32,159,157,185,184,186,143,187,0]),([w59,w67,w80,w91,w108,w116,w121],[14,2,7,29,18,5,26,12,8,16,20,27,10,3,11,19,31,261,223,263,266,264,262,265,0]),([w48,w59,w67,w80,w91,w108,w116,w121],[8,18,5,33,7,14,10,19,26,12,11,64,62,88,31,20,266,262,277,279,0]),([w2,w53,w67,w80,w95,w108,w116],[10,18,4,13,51,24,1,8,7,11,14,2,49,26,6,42,12,3,40,15,16,250,289,235,253,257,199,0]),([w6,w48,w53,w67,w95,w108,w116],[1,3,33,8,17,15,24,9,21,29,2,56,28,13,35,14,42,12,246,250,278,307,0]),([w48,w59,w67,w91,w108,w116,w125],[8,18,5,35,27,14,2,29,12,7,33,19,11,3,10,25,17,31,6,20,9,321,230,322,302,304,261,264,323,0]),([w4,w53,w67,w80,w81,w95,w108,w116],[2,6,13,12,8,25,16,4,15,1,9,64,26,41,18,96,57,7,399,397]),([w53,w67,w78,w80,w95,w108,w116],[4,3,32,13,8,1,49,14,42,12,7,15,16,400,250,397,0]),([w18,w53,w67,w80,w95,w108,w116],[6,8,41,51,37,13,21,1,28,3,15,17,5,40,184,395,415,418,253,397,417,183,186,143,0]),([w59,w67,w78,w90,w95,w108,w116],[4,3,13,16,14,17,5,12,25,32,118,119,37,23,8,7,68,15,400,186,143,163]),([0x00000000a8a8a8a8,w59,w67,w80,w95,w108,w116],[3,4,13,5,2,7,21,16,28,37,1,26,11,23,15,246,184,474,154,203]),([w59,w67,w80,0xfcfcfcfc54545454,w95,w108,w116],[4,3,17,13,16,5,14,32,12,8,11,15,400,501,186]),([0x00000000a0a0aaaa,w59,w67,w80,w95,w108,w116],[10,25,19,6,51,15,37,11,3,14,8,12,2,21,28,16,1,26,184,235,474,154,197,137,238,234]),([w59,w67,w80,w91,w108,w116,w119],[17,3,16,14,2,8,5,12,29,20,1,27,32,19,31,260,573,266,493]),([0x0808080888888888,w18,w67,w80,w95,w108,w116],[4,17,3,13,5,14,6,2,23,25,22,1,10,104,32,159,157,672,186,143,184,187,0]),([w18,0xc4c4c4c444444444,w67,w80,w95,w108,w116],[4,17,3,13,14,5,6,10,23,25,22,40,1,79,2,8,159,673,674,466,184,182,143])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x6_ok : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
noncomputable def stop_G7x7 : List StP := [([w6,w48,w59,w67,w95,w108,w123],[3,5,13,14,7,38,6,29,24,28,9,1,19,55,10,56,246,314,315]),([w4,w57,w67,w80,w95,w108,w116],[7,3,2,13,11,5,33,6,4,14,12,25,22,9,15,209,471,467,186]),([w4,w58,w67,w80,w95,w108,w116],[10,7,6,12,4,13,11,33,24,2,5,9,3,14,30,21,28,37,65,19,60,15,354,186,481,482]),([0x0f0fffff0c0ccccc,w59,w67,w80,w95,w108,w116],[12,16,15,27,17,5,4,14,1,6,53,2,25,36,55,168,211,619,184,169,620])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x7_ok : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
noncomputable def stop_G7x8 : List StP := [([w16,w59,w67,w80,w95,w108,w116],[8,41,6,51,46,37,21,28,1,3,40,17,15,24,5,184,395,412,378,415,197,137,411,375,0]),([w24,w59,w67,w80,w95,w108,w116],[1,10,7,18,4,14,50,13,8,16,41,2,46,40,17,3,487,378,143,137,197,375,273,488,489,401,0]),([w59,w67,0xf0f00000fafaaaaa,w80,w95,w108,w116],[2,15,16,7,4,19,22,12,3,21,27,17,28,9,365,396,473,137,197,514]),([w8,w59,w67,w80,w95,w106,w116],[1,17,3,24,16,4,20,11,13,10,6,44,23,15,39,36,46,12,89,145,635,341]),([w16,w18,w67,w80,w95,w108,w116],[10,7,18,4,51,1,13,8,41,15,6,17,40,5,3,184,675,395,415,159,250,417,186,0]),([w18,w67,w80,w84,w95,w108,w116],[2,7,18,4,1,5,21,6,23,39,36,34,25,17,3,44,19,13,415,677,345,159,347,184,417,182]),([w59,w67,w80,w84,w95,w108,w116],[2,1,7,18,4,5,21,6,39,23,17,36,3,44,19,13,284,415,677,345,159,347,197,184]),([w50,w59,w67,w80,w95,w108,w116],[10,25,33,46,23,37,2,3,14,12,17,40,1,22,6,15,184,683,679,680,197,137,353,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x8_ok : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
noncomputable def stop_G7x9 : List StP := [([w59,w67,w80,w95,w108,w116,0xffffffff5f5f0000],[10,1,7,19,18,14,15,11,6,34,2,51,3,4,163,236,235,234,137,197,182,154]),([0x000000005f5f0000,w59,w67,w80,w95,w108,w116],[24,8,36,18,19,15,21,14,1,6,4,25,27,2,17,3,28,34,9,163,241,240,238,137,197,239,223]),([w59,w67,w80,w95,w105,w108,w116],[14,2,7,18,4,27,11,13,12,5,21,16,39,1,9,3,274,163,241,223,137,197,225,271,272,273]),([0xa0a0a0a0ffffa0a0,w59,w67,w80,w95,w108,w116],[2,12,7,16,15,19,22,21,4,3,27,17,28,9,338,333,334,137,197,335]),([w25,w59,w67,w80,w91,w116],[2,12,7,85,20,1,10,4,6,8,23,25,19,62,302,686,161,465,233,338,413,266,685,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x9_ok : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
noncomputable def stop_G7x10 : List StP := [([w3,w55,w67,w80,w95,w108,w116],[10,7,18,30,1,13,20,4,8,11,14,23,6,33,24,41,3,22,21,2,28,37,42,65,389,184,390]),([w3,w59,w67,w80,w95,w104,w116],[10,7,18,30,1,13,20,4,6,39,11,44,19,23,3,37,21,28,16,34,42,184,393]),([0x00000000cfcf0000,w59,w67,w80,w95,w108,w116],[24,8,43,3,13,20,6,25,21,14,4,1,27,2,28,40,34,9,163,567,565,184,169,534,546,239,566]),([0x30303030ffff3030,w59,w67,w80,w95,w108,w116],[1,2,17,16,15,4,27,14,41,3,8,13,20,9,12,11,6,341,580,581,582,184,169,578,579]),([w59,w67,w80,w95,w108,w116,0xffffffff3030f0f0],[3,43,13,5,4,16,14,2,1,27,29,8,12,15,259,565,143,585]),([w59,w66,w67,w80,w91,w116],[17,3,48,1,2,12,5,29,36,4,8,9,209,644,370,233,338])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x10_ok : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
noncomputable def stop_G7x11 : List StP := [([w59,w67,w80,w95,w105,w108,w116,w121],[14,10,7,18,11,12,16,13,39,26,8,5,57,4,163,275,276]),([w59,w67,w80,w95,w108,w116,0xffffffffcfcf0000],[10,1,7,18,13,14,20,11,6,34,2,50,26,3,4,163,564,562,184,169,539,563]),([w59,w67,w76,w80,w95,w108,w122],[14,2,18,13,70,7,9,34,21,1,43,52,6,24,66,25,23,3,77,28,56,38,45,589,162,591,139,590]),([w6,w59,w67,w80,w95,w108,w122],[3,70,13,6,24,34,2,9,38,21,1,29,7,66,14,55,56,291,592,163,589,139]),([w59,w67,0xcfcf0f0fcccc0000,w80,w95,w108,w116],[3,13,20,43,4,14,2,6,21,27,12,28,1,39,11,299,589,607,577,568]),([w8,w59,0xccccccccfcfccccc,w80,w95,w108,w116],[126,18,8,15,1,21,28,14,4,20,16,23,89,46,37,616,539,341,712,711,143])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x11_ok : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
noncomputable def stop_G7x12 : List StP := [([w38,w48,w53,w67,w80,w95,w116],[24,8,6,34,46,27,13,3,21,33,2,58,40,15,49,215,250,249]),([0xa0a00000aaaa0000,w59,w67,w80,w95,w108,w116],[8,41,6,26,20,13,21,9,30,1,3,17,27,28,24,5,184,395,437,438,197,137,333,427]),([0x5f5f000055550000,w59,w67,w80,w95,w108,w116],[1,30,10,7,6,4,39,5,3,46,27,36,9,34,17,13,337,702,345,137,197,184,330,438]),([0x0a0aaaaa0000aaaa,w59,w67,w80,w95,w108,w116],[10,25,20,23,6,13,37,3,8,14,24,17,21,28,1,22,184,680,704,694,154,197,137,238])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x12_ok : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := rfl
noncomputable def stop_G7x13 : List StP := [([w47,w59,w67,w95,w108,w116,w125],[10,18,35,27,14,13,1,5,7,29,86,33,11,3,2,12,21,17,28,15,22,19,41,25,229,143,230,228,150]),([w38,w59,w67,w95,w108,w116,w125],[1,10,33,14,35,7,11,19,27,3,8,110,36,29,2,92,12,21,28,25,17,242,143,230,150,243]),([w59,w67,w80,w95,w108,0xffffa0a0a0a0a0a0,w116],[14,2,7,18,13,4,11,27,21,19,12,16,9,5,3,46,223,330,332,331,137,197,290]),([0x0f0f0000afafaaaa,w59,w67,w80,w95,w108,w116],[2,16,5,45,12,21,7,4,51,3,14,25,6,17,198,401,517,137,197]),([w6,w33,w59,w67,w74,w95,w108],[3,16,24,17,15,22,5,29,9,27,38,28,63,56,13,246,621,318]),([w19,w59,w67,w95,w108,w116,w125],[2,18,13,8,5,35,7,29,22,27,6,25,11,3,105,21,17,28,653,248,654,560,150,228])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x13_ok : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := rfl
noncomputable def stop_G7x14 : List StP := [([w59,w67,w80,0xfcfcfcfc0000fcfc,w95,w108,w116],[14,32,17,18,15,4,1,8,23,41,20,52,6,12,11,44,3,45,551,552,184,169,547,549,538,548,376,550,202]),([w59,w67,w80,w89,w95,w108,w116],[3,13,34,43,16,2,14,45,12,11,10,44,1,9,485,547,596,562,576,0]),([w59,w67,w80,0xf3f33333f0f00000,w95,w108,w116],[14,53,7,18,15,4,5,29,21,27,1,6,22,8,17,3,45,453,645,318,184,169,646,533,618,534]),([w59,w67,w80,w95,w108,w116,0xffffffff0a0aaaaa],[17,3,13,22,5,10,2,12,6,23,4,246,163,652,197,651,375])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x14_ok : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := rfl
noncomputable def stop_G7x15 : List StP := [([w6,w59,w67,w80,w95,w104,w108,w116],[12,8,6,1,5,18,9,10,19,39,11,50,7,4,57,72,71,106,13,498,351,143,139]),([0xaaaaaaaa0a0aaaaa,w59,w67,w80,w95,w108,w116],[10,25,6,5,23,13,37,11,3,2,34,8,15,1,16,184,353,664,137,197,665]),([0x55550000f5f50000,w59,w67,w80,w95,w108,w116],[39,16,21,1,22,7,4,5,6,46,11,34,23,36,3,198,696,353,137,197,665]),([0x0000aaaaa0a0aaaa,w59,w67,w80,w95,w108,w116],[10,25,19,23,6,15,37,11,3,14,8,12,2,21,28,16,1,184,235,678,154,197,137,284,282,238]),([0x0a0a0a0aaaaa0a0a,w59,w67,w80,w95,w108,w116],[8,41,6,5,23,13,37,21,1,3,17,34,28,24,184,616,375,415,715,137,197,378])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x15_ok : K true stop_T stop_t 6 stop_D6 stop_G7x15 = true := rfl
noncomputable def stop_G7x16 : List StP := [([w59,w67,w80,w95,w108,w116,0xffffffffa0a00000],[14,2,7,18,13,21,11,26,12,5,16,15,1,27,3,143,223,222,224,137,197]),([w59,w67,w80,w95,0xffff00005f5f0000,w108,w116],[2,28,37,18,14,1,21,19,8,23,11,286,287,143,283,197,163]),([0x000000000a0aaaaa,w59,w67,w80,w95,w108,w116],[10,25,6,5,26,13,9,11,3,22,2,12,1,23,16,15,184,515,351,197,137,479,353]),([w18,w65,w67,w80,w95,w108,w116],[24,3,34,43,13,23,1,2,25,44,10,6,40,183,593,589,415,365,184,186,143,0]),([w59,w65,w67,w80,w91,w116,w125],[3,24,26,11,14,48,5,12,2,10,71,61,20,35,7,9,264,570,605,265,595,600]),([0xaaaaaaaaa0a00000,w59,w67,w80,w95,w108,w116],[59,11,33,46,26,28,5,21,9,14,3,1,8,27,6,22,184,430,222,660,197,137,379,661])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x16_ok : K true stop_T stop_t 6 stop_D6 stop_G7x16 = true := rfl
noncomputable def stop_G7x17 : List StP := [([w59,w67,w68,w80,w91,w116],[4,3,14,10,1,5,78,85,7,20,2,12,209,569,237,465,233,570]),([w59,w65,w67,w76,w80,w91,w116],[3,43,12,14,32,71,9,20,85,2,61,11,35,597,595,601,570,600,0]),([w1,w59,w67,w77,w95,w108,w116],[1,10,52,14,4,36,124,23,6,45,8,7,3,41,43,2,21,11,5,50,103,129,28,37,338,374,355,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x17_ok : K true stop_T stop_t 6 stop_D6 stop_G7x17 = true := rfl
noncomputable def stop_G7x18 : List StP := [([w6,w38,w59,w67,w95,w108,w116],[3,33,24,8,9,110,19,36,2,1,11,21,28,29,50,56,35,14,12,246,143,244,242]),([w4,w67,w80,w85,w95,w108,w116],[2,16,22,1,12,54,7,44,30,21,9,6,39,34,25,3,36,83,17,28,37,198,346,344,345,225]),([w6,w59,w67,w85,w95,w108,w116],[2,16,1,22,11,20,7,9,29,44,21,6,39,36,3,50,17,28,35,56,198,349,348,211]),([w4,w19,w67,w80,w95,w108,w116],[10,18,13,5,7,12,22,30,4,25,6,3,2,21,9,105,83,60,17,28,37,248,346,143,516,184]),([w6,w59,w67,w74,w95,w108,w123],[3,17,6,24,5,22,38,44,9,56,1,28,29,10,13,55,246,314,621]),([w59,w67,w80,w91,w106,w116],[17,3,29,14,10,12,71,5,66,39,9,16,209,632,631,633,537]),([w6,w19,w59,w67,w95,w108,w116],[3,5,8,9,13,6,2,17,25,23,22,35,246,656,143,248,478,228]),([w6,w51,w59,w67,w95,w108,w116],[15,33,2,19,11,12,3,21,7,9,29,14,25,23,17,28,35,56,198,324,211])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x18_ok : K true stop_T stop_t 6 stop_D6 stop_G7x18 = true := rfl
noncomputable def stop_G7x19 : List StP := [([w4,w55,w67,w80,w95,w108,w116],[10,25,6,46,4,12,11,20,33,24,2,9,13,22,42,65,30,60,3,184,496,389,497,186,482]),([w8,w59,w67,w80,w95,w107,w116],[18,8,7,15,1,5,6,4,21,14,20,11,23,44,3,39,70,22,28,37,82,616,374,192])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x19_ok : K true stop_T stop_t 6 stop_D6 stop_G7x19 = true := rfl
noncomputable def stop_G7x20 : List StP := [([w4,w53,w67,w80,w95,w104,w116],[12,39,11,16,28,13,3,44,4,21,9,15,58,84,19,40,37,365,184,404]),([w59,w67,w80,0xfafaaaaaf0f00000,w95,w108,w116],[14,2,7,18,15,4,27,11,1,5,6,21,46,22,59,8,3,9,453,457,222,458,137,197]),([w59,w67,w80,w95,w104,w108,w116,w125],[2,12,6,5,1,18,8,11,4,19,34,39,10,57,35,7,71,69,13,9,354,329,143,139]),([w59,w67,w80,w95,w108,w116,0xfffffffffcfc0000],[14,10,7,6,44,1,3,39,11,34,20,45,27,21,28,4,163,533,535,536,184,169,534]),([0x00000000fcfc0000,w59,w67,w80,w95,w108,w116],[1,3,43,4,6,15,24,20,25,2,23,10,13,34,45,167,163,540,184,169,539,355]),([0x3333ffff3030f0f0,w59,w67,w80,w95,w108,w116],[3,43,5,34,13,16,24,8,2,1,29,15,12,259,534,603,568,562]),([w26,w59,w65,w67,w80,w91,w116],[3,48,1,43,26,12,2,20,10,11,9,61,19,38,610,595,611,570]),([w59,w67,w77,w95,w108,w116,w125],[18,5,8,45,14,21,1,11,4,29,36,92,3,52,6,75,43,7,37,9,616,690,143,689,691])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x20_ok : K true stop_T stop_t 6 stop_D6 stop_G7x20 = true := rfl
noncomputable def stop_G7x21 : List StP := [([w59,w67,w80,w95,w103,w108,w121],[2,14,7,18,11,13,12,4,19,26,16,23,21,27,39,6,3,8,28,37,5,101,223,237,267,268,216]),([w8,w59,w67,w80,w95,w108,w121],[24,8,36,18,15,21,4,20,14,28,26,11,6,23,27,2,3,13,101,37,163,223,269,143,270]),([w59,w67,w80,w95,w108,w116,0xfffffffff5f50000],[10,1,7,6,5,45,3,11,22,34,2,27,12,21,28,50,4,163,351,352,222,137,197,205]),([0x00000000f5f50000,w59,w67,w80,w95,w108,w116],[22,36,18,10,5,45,12,6,2,4,25,51,1,17,8,34,3,163,356,282,137,197,353,355,357]),([0x0a0a0a0affff0a0a,w59,w67,w80,w95,w108,w116],[16,2,24,15,8,4,5,51,6,1,7,41,14,17,3,198,377,375,137,197,380]),([w8,w59,w67,w80,w95,w108,w119],[3,17,4,16,1,74,8,14,27,115,43,20,29,13,114,37,260,163,143,574]),([w6,w59,w65,w67,w80,w91,w116],[3,48,24,5,2,10,1,11,9,19,20,12,61,38,298,606,595,570]),([w5,w59,w67,w82,w95,w108,w116],[1,10,6,7,80,22,11,3,4,15,36,2,55,99,16,43,12,97,21,8,28,41,13,34,9,163,714,374,239,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x21_ok : K true stop_T stop_t 6 stop_D6 stop_G7x21 = true := rfl
noncomputable def stop_D7 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BN (BL stop_G7x2) (BL stop_G7x3))) (BN (BN (BL stop_G7x4) (BL stop_G7x5)) (BN (BL stop_G7x6) (BL stop_G7x7)))) (BL stop_G7x8)) (BN (BL stop_G7x9) (BN (BL stop_G7x10) (BL stop_G7x11)))) (BN (BN (BN (BL stop_G7x12) (BL stop_G7x13)) (BN (BN (BN (BL stop_G7x14) (BL stop_G7x15)) (BL stop_G7x16)) (BL stop_G7x17))) (BN (BL stop_G7x18) (BN (BN (BL stop_G7x19) (BL stop_G7x20)) (BL stop_G7x21)))))
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x0_ok) (LL stop_B stop_W stop_I6 stop_G7x1_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x2_ok) (LL stop_B stop_W stop_I6 stop_G7x3_ok))) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x4_ok) (LL stop_B stop_W stop_I6 stop_G7x5_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x6_ok) (LL stop_B stop_W stop_I6 stop_G7x7_ok)))) (LL stop_B stop_W stop_I6 stop_G7x8_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x9_ok) (LN (LL stop_B stop_W stop_I6 stop_G7x10_ok) (LL stop_B stop_W stop_I6 stop_G7x11_ok)))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x12_ok) (LL stop_B stop_W stop_I6 stop_G7x13_ok)) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x14_ok) (LL stop_B stop_W stop_I6 stop_G7x15_ok)) (LL stop_B stop_W stop_I6 stop_G7x16_ok)) (LL stop_B stop_W stop_I6 stop_G7x17_ok))) (LN (LL stop_B stop_W stop_I6 stop_G7x18_ok) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x19_ok) (LL stop_B stop_W stop_I6 stop_G7x20_ok)) (LL stop_B stop_W stop_I6 stop_G7x21_ok)))))
noncomputable def stop_G8x0 : List StP := [([w48,w59,w67,w80,w91,w108,w116],[4,3,17,8,5,27,10,33,19,14,9,2,6,12,31,20,209,326,321,266,302,0]),([w59,w67,w80,w95,w108,w116,w117],[2,12,16,15,7,5,11,23,8,22,1,51,198,199,359,211,291,357,0]),([w17,w59,w67,w80,w91,w108,w116],[8,23,6,5,22,2,4,7,1,3,16,24,17,31,20,321,301,373,358,369,361,265,302,0]),([w4,w59,w67,w80,w95,w108,w116,w125],[10,6,5,13,11,30,3,4,8,12,9,248,195,521,150,186,151,425,192,290,469,467,280,394,0]),([w59,w67,w80,w90,w91,w108,w116],[9,14,16,32,5,10,3,17,1,11,12,8,53,31,20,209,321,545,302,0]),([w29,w59,w67,w80,w91,w108,w116],[4,3,17,22,78,5,27,12,9,16,1,18,2,8,31,20,209,265,575,321,266,302,0]),([w59,w67,w76,w80,w91,w108,w116],[32,12,7,52,8,1,9,6,5,14,17,3,11,35,31,302,181,180,492,321,161,465,301,266,265,542,0]),([w6,w59,w67,w80,w91,w108,w116],[24,8,16,20,11,9,10,1,2,19,3,14,12,38,31,631,246,200,523,302,321,266,265,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x0_ok : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
noncomputable def stop_G8x1 : List StP := [([w33,w43,w59,w80,w95,w108,w116],[30,29,16,15,8,7,10,26,59,2,32,18,13,79,5,22,145,157,171,172,0]),([w4,w59,w67,w80,w95,w108,w116,w123],[17,13,18,5,25,2,4,59,1,6,10,11,209,248,512,197,0]),([w59,w67,w80,w95,w107,w108,w116],[2,1,7,9,12,10,6,11,5,39,16,44,192,693,211,147,241,280,139,376,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x1_ok : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
noncomputable def stop_G8x2 : List StP := [([w59,w67,w80,w95,w108,w116,w120],[17,3,13,11,12,5,22,16,26,15,2,32,145,156,155,157,163,143,168,139,0]),([w43,w59,w67,w80,w95,w108,w116,w125],[5,26,14,6,15,11,16,2,30,1,35,9,147,190,196,195,157,191,163,197,189,0]),([w26,w43,w59,w67,w80,w95,w108,w116],[30,15,16,2,17,5,11,9,1,26,38,153,157,190,205,206,207,0]),([w59,w67,w80,w95,w108,w116,w121],[2,18,13,7,8,15,11,26,14,16,10,12,5,195,258,212,260,143,163,0]),([w48,w59,w67,w80,w95,w108,w116,w121],[8,18,13,7,26,14,2,12,19,27,3,15,33,21,11,64,215,143,280,277,251,213,247,279,258,226,0]),([w39,w48,w59,w67,w80,w95,w108,w116],[18,13,10,24,19,7,26,14,3,21,8,27,1,25,64,248,215,143,258,216,279,277,0]),([w48,w59,w67,w95,w108,w116,w125],[8,19,35,2,15,7,11,27,18,29,14,36,25,17,9,279,195,139,248,215,216,211,259,143,205,0]),([w53,w59,w67,w80,w95,w108,w116,w125],[2,18,4,8,11,15,1,40,6,5,58,3,35,7,16,9,252,229,426,147,395,425,163,421,422,0]),([w26,w53,w59,w67,w80,w95,w108,w116],[2,18,7,4,15,1,11,16,9,5,58,17,3,40,38,439,395,442,229,153,421,443,0]),([w53,w59,w67,w80,w91,w116],[4,17,47,10,2,29,5,48,1,9,42,8,19,20,209,445,0]),([w54,w59,w67,w80,w91,w108,w116],[59,11,33,20,7,14,1,4,10,3,9,6,12,19,31,302,301,464,452,369,465,265,321,0]),([w4,w59,w67,w80,w91,w108,w116],[17,3,4,2,20,10,25,6,19,9,30,29,16,8,31,209,475,302,354,321,399,0]),([w59,w67,w80,w95,w108,w116,0xffffffffc0c0c0c0],[3,7,4,11,1,5,2,8,15,14,18,12,16,208,145,528,143,310]),([w59,w67,w80,w95,w108,w116,w119],[29,16,15,12,2,8,17,1,5,210,572,260,571,143,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x2_ok : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
noncomputable def stop_G8x3 : List StP := [([w48,w59,w67,w80,w95,w108,w116,w123],[13,18,109,4,19,7,67,26,17,1,33,14,10,248,209,311,247,143,0]),([w33,w48,w59,w67,w80,w95,w108,w116],[16,15,19,8,33,4,21,30,26,24,2,7,209,216,319,143,320,215,139,318,0]),([w59,w67,w80,w88,w95,w108,w116],[4,3,14,2,7,26,12,53,16,1,11,10,15,209,532,139,210,537,233,0]),([w59,w67,w80,w95,w108,w116,w118],[3,7,11,1,5,2,10,12,16,13,15,208,145,554,139]),([w8,w55,w59,w67,w80,w95,w108,w116],[17,3,15,2,16,24,4,22,21,20,28,13,1,46,209,616,338,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x3_ok : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
noncomputable def stop_G8x4 : List StP := [([w4,w17,w67,w80,w95,w108,w116],[2,6,5,15,8,4,1,12,7,22,49,108,17,3,9,198,366,354,208,150,364,0]),([w4,w53,w67,w80,w95,w108,w116],[17,3,1,4,2,8,12,25,13,9,6,15,11,10,5,16,209,402,395,184,186,0]),([w2,w4,w59,w67,w80,w95,w108,w116],[10,6,13,11,28,19,4,2,30,9,15,25,60,16,354,290,212,291,195,143,474,475,0]),([w57,w59,w67,w80,w95,w108,w116],[7,3,11,5,15,4,2,59,33,14,9,32,6,209,470,211,143,616,157,184,0]),([0x88888888aaaaaaaa,w59,w67,w80,w95,w108,w116],[17,3,5,2,11,15,10,4,6,30,9,16,209,639,198,143,184,365]),([w58,w59,w67,w80,w95,w108,w116],[18,13,2,7,9,10,11,19,15,14,33,195,480,211,354,259,139,144,290,216,616,0]),([w49,w59,w67,w80,w95,w108,w116],[2,18,13,9,7,5,10,6,26,30,205,701,150,139,438,210,299,184,365,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x4_ok : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := rfl
noncomputable def stop_G8x5 : List StP := [([w4,w59,w67,w78,w80,w95,w108,w116],[13,18,32,6,4,5,9,25,30,3,8,24,23,12,60,7,41,399,248,485,479,143,494,150,467,474,394,280,0]),([w4,w59,w67,w80,w90,w95,w108,w116],[16,44,32,9,21,6,17,15,5,30,11,8,209,186,502,500,163,365,0]),([w4,w29,w59,w67,w80,w95,w108,w116],[17,8,18,13,5,4,67,1,6,10,11,248,209,507,143,139,150,0]),([w4,w6,w59,w67,w80,w95,w108,w116],[10,18,13,5,12,30,6,3,21,8,11,7,4,9,72,248,198,199,522,165,435,143,523,0]),([w6,w33,w59,w67,w80,w95,w108],[30,16,15,8,1,29,5,4,9,27,10,7,63,198,435,648,246,0]),([w59,w67,w80,w95,w108,w116,0xffffffff0f0f0000],[2,12,15,16,7,19,14,11,50,198,523,670,234,211,167,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x5_ok : K true stop_T stop_t 7 stop_D7 stop_G8x5 = true := rfl
noncomputable def stop_G8x6 : List StP := [([w40,w59,w67,w80,w95,w108,w116],[4,3,13,32,22,8,5,11,12,16,15,145,143,140,142,150,0]),([w43,w59,w67,w76,w80,w95,w108,w116],[17,52,45,5,30,32,6,9,1,2,11,35,161,157,182,188,190,143,139,180,189,0]),([w6,w43,w59,w67,w80,w95,w108,w116],[3,14,5,13,11,16,2,9,22,1,30,38,15,167,199,189,157,190,198,143,197,173,200,163,0]),([w48,w59,w67,0xecececececececec,w80,w95,w108,w116],[9,15,18,10,17,19,14,12,86,1,33,209,215,214,143,217]),([w2,w59,w67,w80,w95,w108,w116],[10,19,24,4,15,2,7,11,3,8,14,12,1,25,26,16,143,290,246,199,163,216,197,154,258,0]),([w48,w53,w67,w80,w95,w108,w116],[4,3,1,17,8,10,26,33,13,24,42,12,2,15,9,209,303,250,229,0]),([w6,w48,w59,w67,w95,w108,w116],[10,19,9,15,24,17,11,2,8,3,35,1,38,14,143,323,199,246,248,216,279,0]),([w6,w17,w59,w67,w95,w108,w116],[8,6,5,15,9,2,7,1,29,22,25,36,24,11,23,50,198,199,371,211,291,0]),([w53,w59,w67,w76,w80,w95,w108,w116],[3,32,17,8,9,45,1,24,5,58,11,52,4,35,400,395,416,250,229,422,0]),([w6,w53,w59,w67,w80,w95,w108,w116],[3,8,16,15,1,9,21,13,2,11,24,5,58,38,246,422,395,229,143,198,250,163,0]),([w37,w59,w67,w80,w95,w108,w116],[2,12,16,15,4,5,8,1,9,14,34,198,199,447,143,210,291,0]),([w4,w59,w67,w80,w81,w95,w108,w116],[6,13,21,30,4,5,12,9,68,8,1,26,60,3,7,399,248,186,474,479,0]),([w59,w67,w78,w80,w95,w108,w116],[18,13,4,32,8,14,5,15,25,24,49,3,7,16,143,182,474,400,486,248,363,197,0]),([0xa8a8a8a8a8a8a8a8,w59,w67,w80,w95,w108,w116],[4,3,5,2,7,13,10,26,33,11,14,30,15,209,529,139,150,184,215,0]),([w46,w59,w67,w80,w95,w108,w116],[4,3,5,13,32,7,8,26,11,6,22,16,15,209,557,143,150,184,560,190,0]),([0x30303030f0f0f0f0,w59,w67,w80,w95,w108,w116],[3,13,27,10,9,1,5,2,208,143,145,150,613]),([w59,w67,w79,w80,w95,w108,w116],[14,6,9,15,2,5,7,12,8,32,1,16,17,211,628,400,143,629,248,0]),([w59,w67,0xf0f0f0f030303030,w80,w95,w108,w116],[18,13,27,22,9,32,8,5,210,208,143,637,145]),([w59,w62,w67,w80,w95,w108,w116],[2,12,16,15,4,5,9,8,1,198,197,640,246,143,0]),([w18,w67,w80,w95,w108,w116],[2,1,5,4,7,14,13,10,23,18,25,6,70,363,150,415,210,143,186,0]),([w18,w59,w67,w80,w95,w108,w116],[2,18,13,4,7,5,10,6,23,70,182,363,150,415,210,485,143,186,184,365,0]),([w59,w67,w80,w91,w108,w116,w125],[14,8,6,5,4,27,1,2,11,3,12,35,31,16,20,9,321,191,192,147,302,261,361,265,542,0]),([w56,w59,w67,w80,w95,w108,w116],[2,16,15,5,7,4,8,22,1,24,11,6,3,198,199,281,246,197,0]),([w26,w59,w67,w80,w91,w108,w116],[12,2,16,20,14,7,4,3,1,11,9,17,27,38,31,302,321,609,207,304,153,265,465,0]),([w3,w8,w59,w67,w80,w95,w108,w116],[17,8,3,1,41,2,30,4,24,6,13,23,20,248,209,524,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x6_ok : K true stop_T stop_t 7 stop_D7 stop_G8x6 = true := rfl
noncomputable def stop_G8x7 : List StP := [([w4,w59,w67,0xcccccccceeeeeeee,w80,w95,w108,w116],[17,16,15,5,30,4,7,25,6,2,9,212,209,468]),([0x0000000022222222,w4,w59,w67,w80,w95,w108,w116],[17,44,3,25,40,4,6,2,59,10,1,9,5,248,209,472,467,0]),([w0,w4,w59,w67,w80,w95,w108,w116],[10,6,13,11,5,4,28,2,30,3,9,8,25,1,16,15,354,483,195,186,199,259,467,211,0]),([w7,w59,w67,w80,w95,w108,w116],[29,16,15,14,2,10,1,9,5,17,132,39,210,139,543,246,0]),([w59,w67,w80,w95,w108,w118],[4,3,7,63,1,5,38,10,13,24,16,208,145,554,139]),([w59,w67,w80,0xf3f3f3f300000000,w95,w108],[4,17,3,1,5,29,208,145,555,139,150]),([w59,w67,w76,w80,w95,w108,w123],[14,18,13,7,1,5,4,32,9,76,26,6,77,38,27,410,622,150,400,310,314,623,0]),([w6,w59,w67,w80,w95,w108,w123],[6,14,13,5,1,63,9,4,18,38,93,7,76,29,77,55,211,623,246,198,314,137,150,0]),([w59,w67,w80,w91,w108,w116,w123],[17,3,4,14,29,1,16,7,5,2,18,12,39,10,31,20,209,265,630,631,321,0]),([w33,w59,w67,w80,w91,w108,w116],[30,16,17,29,1,10,4,8,3,2,5,19,31,209,302,650,321,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x7_ok : K true stop_T stop_t 7 stop_D7 stop_G8x7 = true := rfl
noncomputable def stop_G8x8 : List StP := [([w59,w67,w74,w80,w95,w108,w116,w124],[14,2,6,21,15,5,12,7,34,27,3,16,11,45,80,459,143,280,662,222,456,455,663]),([w8,w59,w67,0xccccccccffffcccc,w80,w95,w108,w116],[16,17,30,15,4,24,7,36,18,20,23,10,212,209,709]),([0x0000000033330000,w8,w59,w67,w80,w95,w108,w116],[17,14,3,1,36,10,4,20,8,18,40,15,23,248,209,710,341,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x8_ok : K true stop_T stop_t 7 stop_D7 stop_G8x8 = true := rfl
noncomputable def stop_G8x9 : List StP := [([w59,w66,w67,w80,w95,w108,w116],[17,3,1,2,11,12,4,8,16,15,9,209,643,198,143,233,338,0]),([w19,w59,w67,w74,w80,w95,w108,w116],[2,4,18,15,5,21,37,7,22,16,1,13,560,459,209,143,219,248]),([w59,w67,w74,w80,0xfcfcccccfcfccccc,w95,w108,w116],[9,16,14,15,5,53,17,12,18,4,40,209,459,658,143,217,455]),([w5,w8,w59,w67,w80,w95,w108,w116],[18,8,7,1,15,21,22,4,20,11,23,36,6,24,82,616,212,698,167,143,145,355,192,523,0]),([w8,w59,w67,w77,w80,w95,w108,w116],[1,10,52,46,14,4,23,36,2,20,5,50,41,6,15,43,3,7,82,248,338,355,375,239,143,280,341,342,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x9_ok : K true stop_T stop_t 7 stop_D7 stop_G8x9 = true := rfl
noncomputable def stop_G8x10 : List StP := [([w30,w59,w67,w80,w95,w108,w116],[4,3,13,10,1,2,18,5,43,11,12,16,15,208,143,584,508,150,0]),([w59,w67,w80,w95,w108,w116,w122],[17,3,10,11,1,20,13,12,6,34,2,208,513,588,163,168,143,139,0]),([w25,w59,w67,w80,w95,w108,w116],[1,10,4,7,14,8,23,52,6,45,2,181,684,150,210,378,161,143,233,338,374,0]),([0x0000f0f0f0f0f0f0,w59,w67,w80,w95,w108,w116],[2,12,16,15,4,5,8,23,14,6,198,523,708,143,210,167])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x10_ok : K true stop_T stop_t 7 stop_D7 stop_G8x10 = true := rfl
noncomputable def stop_G8x11 : List StP := [([w47,w59,w67,w80,w95,w108,w116],[4,86,3,13,1,5,33,26,22,10,19,14,7,12,15,209,143,220,150,0]),([w38,w59,w67,w80,w95,w108,w116],[4,3,1,10,17,8,14,34,33,19,9,2,12,46,209,221,143,150,233,237,242,0]),([w54,w59,w67,w74,w80,w95,w108,w116],[59,33,14,20,53,1,7,4,9,6,22,17,34,12,15,3,453,460,225,452,143,463,461,462,455,456,459,139,0]),([w4,w59,w67,w74,w80,w95,w108,w116],[10,18,5,7,15,30,4,53,6,25,9,34,1,12,17,3,13,248,454,394,225,143,456,455,467,469,0]),([w19,w59,w67,w80,w95,w108,w116],[4,3,2,13,23,10,5,7,6,22,16,15,209,219,143,150,184,560,653,0]),([w51,w59,w67,w80,w95,w108,w116],[10,4,25,2,27,19,18,15,33,14,12,17,9,226,668,139,232,211,184,150,215,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x11_ok : K true stop_T stop_t 7 stop_D7 stop_G8x11 = true := rfl
noncomputable def stop_G8x12 : List StP := [([w4,w23,w59,w67,w80,w95,w108,w116],[16,2,45,19,12,8,7,6,4,50,25,30,5,17,3,198,520,394,231,518,519,365,184,467,469,0]),([w59,w67,w80,w95,w106,w108,w116],[17,3,14,10,11,4,39,6,12,1,9,44,16,209,636,212,143,168,537,0]),([w33,w59,w67,w74,w80,w95,w108,w116],[16,30,3,10,4,1,8,22,26,2,7,5,15,209,453,647,143,320,455,459,139,318,0]),([w59,w67,w74,w95,w108,w116,w125],[14,2,18,35,12,8,11,5,27,22,15,7,29,53,3,17,36,9,192,663,139,248,655,453,459,147,211,143,609,0]),([w59,w67,0xf0f00000ffff0000,w80,w95,w108,w116],[2,1,9,7,14,8,18,15,26,16,20,609,705,150,139,336,210,153,233,338,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x12_ok : K true stop_T stop_t 7 stop_D7 stop_G8x12 = true := rfl
noncomputable def stop_G8x13 : List StP := [([w59,w67,w80,w95,w104,w108,w116],[17,3,2,1,11,30,4,5,6,39,10,23,19,16,13,209,392,365,143,139,354,0]),([w8,w59,w67,w80,w95,w108,w116,w123],[17,18,14,1,36,2,4,20,13,15,10,11,209,248,634,197,0]),([w8,w59,w67,w80,w95,w108,w116,w125],[8,18,1,14,21,11,15,4,6,29,20,3,12,9,616,192,374,692,150,425,151,376,342,341,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x13_ok : K true stop_T stop_t 7 stop_D7 stop_G8x13 = true := rfl
noncomputable def stop_G8x14 : List StP := [([w3,w59,w67,w80,w95,w108,w116],[17,3,10,4,20,13,41,1,23,8,6,11,24,5,2,209,387,248,143,139,0]),([0x55550000ffff0000,w59,w67,w80,w95,w108,w116],[10,7,23,1,8,4,33,36,14,6,2,20,11,452,451,339,210,198,391,143,233,338,150]),([w4,w59,w67,w80,w95,w104,w108,w116],[17,3,39,4,5,16,21,30,44,9,28,1,19,37,13,209,365,354,345,0]),([w6,w59,w65,w67,w80,w95,w108,w116],[3,13,24,11,16,15,2,1,9,21,12,40,38,291,523,600,589,568,198,143,163,0]),([0x0000aaaaaaaaaaaa,w59,w67,w80,w95,w108,w116],[2,7,10,23,25,5,18,13,6,30,4,394,707,150,210,403,198,143,184,365]),([w55,w59,w67,w80,w95,w108,w116],[17,3,8,13,11,20,4,10,33,14,23,2,1,22,6,209,388,616,143,184,139,680,0]),([w8,w59,w67,w80,w82,w95,w108,w116],[1,10,18,46,14,4,36,23,3,20,2,6,21,13,34,41,15,43,7,82,248,338,139,355,239,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x14_ok : K true stop_T stop_t 7 stop_D7 stop_G8x14 = true := rfl
noncomputable def stop_G8x15 : List StP := [([w8,w48,w59,w67,w80,w95,w108,w116],[10,18,24,46,7,4,14,20,8,36,23,13,1,33,15,17,3,248,339,340,226,143,247,213,341,342,150,0]),([w8,w17,w59,w67,w80,w95,w108,w116],[8,16,20,1,22,2,7,6,15,4,23,36,24,17,3,198,383,339,358,381,382,338,163,341,342,0]),([w8,w59,w67,w80,w90,w95,w108,w116],[16,14,3,10,17,1,23,53,43,12,11,15,8,20,209,374,553,500,341,163,338,0]),([w8,w29,w59,w67,w80,w95,w108,w116],[3,17,4,16,22,45,12,43,20,11,23,18,10,209,341,583,506,163,143,139,338,150,0]),([w26,w59,w65,w67,w80,w95,w108,w116],[3,13,43,12,26,2,16,15,14,11,9,40,38,299,589,609,608,568,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x15_ok : K true stop_T stop_t 7 stop_D7 stop_G8x15 = true := rfl
noncomputable def stop_G8x16 : List StP := [([w38,w48,w59,w67,w80,w95,w108,w116],[4,2,18,7,19,24,10,1,237,215,209,221,248,139,143,0]),([w59,w67,w80,w85,w95,w108,w116],[2,4,25,1,27,18,39,5,6,17,22,9,16,20,358,350,139,225,198,227,211,354,233,0]),([w59,w67,w74,w80,w95,w108,w116,w123],[22,18,4,53,7,44,1,5,26,17,10,13,248,209,617,143,455,0]),([0x0f0fffff00000000,w59,w67,w74,w80,w95,w108,w116],[1,10,18,5,14,7,15,34,3,27,2,6,21,36,13,80,248,459,143,659,663]),([w6,w59,w67,w74,w95,w108,w116],[18,22,10,9,53,12,5,17,15,11,35,3,13,38,16,143,523,667,246,453,248,663,0]),([w6,w23,w59,w67,w95,w108,w116],[12,16,8,135,2,9,19,7,11,14,36,29,5,50,198,671,523,211,245,167,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x16_ok : K true stop_T stop_t 7 stop_D7 stop_G8x16 = true := rfl
noncomputable def stop_G8x17 : List StP := [([w59,w65,w67,w80,w95,w108,w116,w125],[3,13,24,26,11,14,15,2,12,6,44,40,35,16,9,259,568,602,192,589,163,197,600,0]),([w59,w67,w80,w95,w108,w116,w124],[2,1,10,7,12,34,5,16,15,11,14,6,192,659,212,260,143,616,0]),([w5,w59,w67,w80,w95,w108,w116],[22,18,10,4,45,5,12,2,17,36,13,34,3,143,246,376,523,163,197,453,137,659,0]),([w59,w67,w80,w95,0xffff00000f0f0000,w108,w116],[12,16,2,7,4,8,19,13,14,17,3,5,198,523,666,246,197,0]),([w1,w8,w59,w67,w80,w95,w108,w116],[8,18,7,1,14,21,15,4,6,20,11,23,36,13,3,616,699,192,374,523,147,341,211,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x17_ok : K true stop_T stop_t 7 stop_D7 stop_G8x17 = true := rfl
noncomputable def stop_G8x18 : List StP := [([w48,w59,w67,w80,w95,w103,w108,w116],[18,21,39,13,14,33,23,4,19,28,12,17,5,1,3,6,15,34,70,280,216,329,143,139,327,328,247,213,0]),([w3,w4,w59,w67,w80,w95,w108,w116],[17,8,41,2,4,12,6,20,5,1,13,9,248,209,387,0]),([w4,w8,w59,w67,w80,w95,w108,w116],[10,18,7,46,12,4,20,25,8,36,30,9,1,6,15,13,17,3,248,339,394,525,342,341,467,469,0]),([w59,w67,w68,w80,w95,w108,w116],[4,3,14,10,1,7,26,8,9,18,46,11,16,2,12,209,561,210,237,233,143,568,0]),([w59,w65,w67,w76,w80,w95,w108,w116],[3,13,43,12,32,9,28,14,2,6,44,40,11,52,45,35,485,589,181,599,568,143,600,0]),([w59,w65,w67,w80,w91,w116],[43,3,4,1,5,29,14,48,2,10,12,20,9,61,19,369,612,0]),([w6,w8,w59,w67,w80,w95,w108,w116],[12,8,6,15,14,21,20,11,29,3,7,4,9,72,616,198,523,700,435,165,143]),([w59,w67,w77,w80,w95,w108,w116],[10,1,4,52,45,5,2,12,43,14,3,7,143,400,355,181,689,248,197,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x18_ok : K true stop_T stop_t 7 stop_D7 stop_G8x18 = true := rfl
noncomputable def stop_D8 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G8x0) (BL stop_G8x1)) (BN (BL stop_G8x2) (BL stop_G8x3))) (BN (BN (BL stop_G8x4) (BL stop_G8x5)) (BN (BL stop_G8x6) (BL stop_G8x7)))) (BL stop_G8x8)) (BN (BL stop_G8x9) (BL stop_G8x10))) (BN (BN (BN (BL stop_G8x11) (BL stop_G8x12)) (BN (BN (BL stop_G8x13) (BL stop_G8x14)) (BL stop_G8x15))) (BN (BL stop_G8x16) (BN (BL stop_G8x17) (BL stop_G8x18)))))
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_G8x0_ok) (LL stop_B stop_W stop_I7 stop_G8x1_ok)) (LN (LL stop_B stop_W stop_I7 stop_G8x2_ok) (LL stop_B stop_W stop_I7 stop_G8x3_ok))) (LN (LN (LL stop_B stop_W stop_I7 stop_G8x4_ok) (LL stop_B stop_W stop_I7 stop_G8x5_ok)) (LN (LL stop_B stop_W stop_I7 stop_G8x6_ok) (LL stop_B stop_W stop_I7 stop_G8x7_ok)))) (LL stop_B stop_W stop_I7 stop_G8x8_ok)) (LN (LL stop_B stop_W stop_I7 stop_G8x9_ok) (LL stop_B stop_W stop_I7 stop_G8x10_ok))) (LN (LN (LN (LL stop_B stop_W stop_I7 stop_G8x11_ok) (LL stop_B stop_W stop_I7 stop_G8x12_ok)) (LN (LN (LL stop_B stop_W stop_I7 stop_G8x13_ok) (LL stop_B stop_W stop_I7 stop_G8x14_ok)) (LL stop_B stop_W stop_I7 stop_G8x15_ok))) (LN (LL stop_B stop_W stop_I7 stop_G8x16_ok) (LN (LL stop_B stop_W stop_I7 stop_G8x17_ok) (LL stop_B stop_W stop_I7 stop_G8x18_ok)))))
noncomputable def stop_G9x0 : List StP := [([w59,w67,w80,w95,w108,w116,w123],[14,7,18,13,4,11,1,2,5,12,15,16,59,32,39,93,10,197,615,209,212,150,139,0]),([w33,w59,w67,w80,w95,w108,w116],[30,29,16,15,1,7,10,5,4,13,8,2,18,74,150,197,642,209,198,139,0]),([w59,w67,w80,w95,w108,w116,w125],[14,6,5,8,15,2,4,27,1,11,12,16,29,35,7,9,139,604,212,195,192,150,137,197,542,0]),([w26,w59,w67,w80,w95,w108,w116],[12,2,16,15,5,8,7,4,27,1,14,11,9,38,150,139,493,205,210,609,197,137,0]),([w59,w67,w80,w91,w108,w116],[14,2,7,4,1,27,29,5,3,10,16,12,17,9,19,31,20,209,154,144,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x0_ok : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
noncomputable def stop_G9x1 : List StP := [([w54,w59,w67,w80,w95,w108,w116],[59,11,33,46,28,1,5,14,4,10,9,12,6,150,169,450,452,208,210,197,139,198,0]),([w4,w59,w67,w80,w95,w108,w116],[2,7,5,10,15,12,4,11,3,25,6,13,30,8,9,16,446,209,150,169,197,139,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x1_ok : K true stop_T stop_t 8 stop_D8 stop_G9x1 = true := rfl
noncomputable def stop_G9x2 : List StP := [([w43,w59,w67,w80,w95,w108,w116],[11,4,5,13,7,2,18,26,14,9,16,1,22,30,32,15,145,170,169,139,154,150,0]),([w27,w59,w67,w80,w95,w108,w116],[4,17,3,13,5,2,1,9,44,12,11,16,14,10,79,15,209,138,197,212]),([w48,w59,w67,w80,w95,w108,w116],[8,19,4,15,24,17,10,2,3,26,33,14,12,9,218,209,139,143,169,197,150,0]),([w17,w59,w67,w80,w95,w108,w116],[8,6,5,23,15,2,34,1,7,24,22,17,16,139,343,169,358,208,211,197,150,198,0]),([w53,w59,w67,w80,w95,w108,w116],[4,17,3,10,8,1,13,9,2,15,11,16,24,5,58,209,386,139,150,0]),([w59,w61,w67,w80,w95,w108,w116],[4,3,40,7,1,2,9,5,12,29,16,8,17,95,15,208,145,527,139,143,526,150,0]),([w59,w67,w80,w90,w95,w108,w116],[14,6,9,44,26,15,32,1,17,10,12,16,11,5,95,8,53,197,139,141,209,210,150,0]),([w20,w59,w67,w80,w95,w108,w116],[5,4,3,7,24,29,15,8,17,32,10,12,98,16,208,145,556,139,154,150,0]),([w29,w59,w67,w80,w95,w108,w116],[22,18,13,27,9,17,11,5,2,12,8,1,16,15,98,197,526,209,139,143,210,150,0]),([w59,w67,w76,w80,w95,w108,w116],[32,52,45,12,5,7,8,1,9,14,11,35,150,362,182,181,210,139,143,169,197,137,542,0]),([w6,w59,w67,w80,w95,w108,w116],[24,8,5,11,9,10,13,16,2,1,12,50,14,29,15,18,38,542,212,199,523,150,139,143,137,197,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x2_ok : K true stop_T stop_t 8 stop_D8 stop_G9x2 = true := rfl
noncomputable def stop_G9x3 : List StP := [([w59,0xcccccccc00000000,w67,w80,w95,w108,w116],[11,20,3,12,1,13,9,10,6,27,2,4,8,93,208,150,614,145,139,154,0]),([0x00000000cccccccc,w59,w67,w80,w95,w108,w116],[17,3,40,9,1,2,27,5,12,11,16,4,32,74,15,208,145,638,150,212,139,615,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x3_ok : K true stop_T stop_t 8 stop_D8 stop_G9x3 = true := rfl
noncomputable def stop_G9x4 : List StP := [([w59,w65,w67,w80,w95,w108,w116],[43,3,4,1,2,12,10,13,9,15,26,11,16,40,208,144,586,139,150,0]),([w32,w59,w67,w80,w95,w108,w116],[4,17,3,1,14,5,2,9,10,11,16,8,13,12,113,20,209,587,212,197]),([w59,w67,w74,w80,w95,w108,w116],[14,2,18,4,1,53,5,17,15,27,10,22,16,12,3,9,209,657,139,143,144,197,150,0]),([w23,w59,w67,w80,w95,w108,w116],[24,8,6,50,2,19,26,45,7,12,3,5,17,16,139,285,144,145,231,211,197,150,198,0]),([w59,w67,w80,w95,w103,w108,w116],[12,39,11,16,21,28,5,13,4,23,1,3,15,150,144,706,145,329,210,198,197,139,0]),([w8,w59,w67,w80,w95,w108,w116],[1,10,7,14,4,20,8,3,11,2,36,16,15,23,46,12,716,209,150,144,197,139,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x4_ok : K true stop_T stop_t 8 stop_D8 stop_G9x4 = true := rfl
noncomputable def stop_D9 : BTree StP := (BN (BN (BN (BN (BL stop_G9x0) (BN (BL stop_G9x1) (BN (BL stop_G9x2) (BL stop_G9x3)))) (BL [])) (BL [])) (BL stop_G9x4))
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LN (LN (LN (LN (LL stop_B stop_W stop_I8 stop_G9x0_ok) (LN (LL stop_B stop_W stop_I8 stop_G9x1_ok) (LN (LL stop_B stop_W stop_I8 stop_G9x2_ok) (LL stop_B stop_W stop_I8 stop_G9x3_ok)))) levelEmpty) levelEmpty) (LL stop_B stop_W stop_I8 stop_G9x4_ok))
noncomputable def stop_G10x0 : List StP := [([w59,w67,w80,w95,w108,w116],[14,2,7,5,4,11,1,27,13,10,18,12,9,16,15,3,384,144,169,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G10x0_ok : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
noncomputable def stop_D10 : BTree StP := (BL stop_G10x0)
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_G10x0_ok)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 24 rfl

def target (x : Fin 6 → Bool) : Bool :=
  (737239261009965168 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def inputWords : List Sig := rootsW [0,1,2,3,4,5]
def raw : Sig := W 0x0a3b3333aaf87070
def sample (r : Row) (i : Fin 6) : Bool := bit r (inputWords.getD i.val zero)

theorem sampled (r : Row) : List.ofFn (sample r) = inputWords.map (bit r) := by
  have h : List.ofFn (fun i : Fin 6 => inputWords.getD i.val zero) = inputWords := rfl
  rw [← h, List.map_ofFn]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem sampleOK : ∀ r : Row, bit r raw = target (sample r) := by
  unfold target
  decide +kernel

theorem executeGoal (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates inputWords).getD C.output zero = raw := by
  apply bit_ext
  intro r
  have h : bit r ((execute C.gates inputWords).getD C.output zero) =
      (C.wires (List.ofFn (sample r))).getD C.output false := by
    rw [← b_read, execute_bits _ _ _ (fun g hg => (legal g hg).1), sampled]
    rfl
  exact h.trans ((correct (sample r)).trans (sampleOK r).symm)

theorem gatePartition (gs : List Gate) :
    gs.countP isNot + gs.countP (fun g => !isNot g) = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases isNot g <;> simp <;> omega

set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 13 ≤ t := by
  obtain ⟨C, legal, length, correct⟩ := h
  change C.gates.length ≤ t at length
  have goal := executeGoal C legal correct
  have nots : 2 ≤ C.gates.countP isNot := by
    let r0 : Row := ⟨4, by decide⟩
    let r1 : Row := ⟨7, by decide⟩
    let r2 : Row := ⟨23, by decide⟩
    let r3 : Row := ⟨55, by decide⟩
    have h0 : wiresLe r0 r1 inputWords := wiresLe_of_all (by decide +kernel)
    have h1 : wiresLe r1 r2 inputWords := wiresLe_of_all (by decide +kernel)
    have h2 : wiresLe r2 r3 inputWords := wiresLe_of_all (by decide +kernel)
    have b0 : bit r0 raw = true := by decide +kernel
    have b1 : bit r1 raw = false := by decide +kernel
    have b2 : bit r2 raw = true := by decide +kernel
    have b3 : bit r3 raw = false := by decide +kernel
    exact two_drops_implies_two_nots (fun g hg => (legal g hg).1) h0 h1 h2 b0 b1 b2 b3 goal
  have bp := baseOK_ok stop_B
  have normalized : nrm true raw = W stop_T := by decide +kernel
  have represented := get_rep (u := true) (execute C.gates inputWords) C.output
  rw [goal] at represented
  unfold Repr at represented
  rw [normalized] at represented
  obtain ⟨b, S, hb, live, subset⟩ := extract (u := true) C.gates inputWords legal (by simp) bp.prop
    (represented.resolve_right (fun hc => hc bp.prop))
  have plain : inputWords.all plainWord = true := bp.plainR
  rw [nrm_map plain] at subset
  have eq : S = inputWords.toFinset := by
    ext a
    constructor
    · exact fun ha => List.mem_toFinset.mpr (subset a ha)
    · intro ha
      obtain ⟨r, s, diff, only⟩ := bp.ess a (List.mem_toFinset.mp ha)
      exact raw_required live inputWords a subset r s diff only
  have steps := list_run (eq ▸ live) inputWords bp.nodup rfl
  obtain ⟨p, bank, run, hit, cost⟩ := contraction (observe_proper bp.prop) steps
    (inputWords.map observe) Reach.start (fun _ hw => Or.inl hw)
  have bound := stop_L p bank run hit
  have part := gatePartition C.gates
  omega

def witness : Circuit := ⟨[⟨.and, [0,4]⟩,⟨.or, [2,5]⟩,⟨.or, [0,5]⟩,⟨.and, [2,5]⟩,⟨.not, [9]⟩,⟨.and, [6,10]⟩,⟨.and, [3,4]⟩,⟨.and, [1,8]⟩,⟨.or, [13,12]⟩,⟨.not, [14]⟩,⟨.or, [11,15]⟩,⟨.or, [14,7]⟩,⟨.and, [16,17]⟩], 18⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 13 := by
  refine ⟨witness, by simp [PEqualNP.MetaComplexity.FanInTwo, witness], by decide, ?_⟩
  decide +kernel

end LB
end PEqualNP.Outside.V_meta_130063__k13

theorem PEqualNP.Outside.V_meta_130063__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (737239261009965168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (737239261009965168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130063__k13.LB.upper, PEqualNP.Outside.V_meta_130063__k13.LB.lower⟩
