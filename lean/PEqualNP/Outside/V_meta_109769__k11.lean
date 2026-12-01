import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109769__k11_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

-- moveBits & lower_iso!
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

-- lower_slice!
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    -- Use gvN_step directly on roots=roots:
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_90 : Nat := 0x50505050000000005050505
def goal_90 : Nat := 0xffccff00ffccff00ff000000ff000000ffccff00ffccff00ff000000ff000000
def roots_90 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_101 : Nat := 0x33000000330000003300000033
def goal_101 : Nat := 0xfafafafaa0a0a0a0f0f0f0f000000000fafafafaa0a0a0a0f0f0f0f000000000
def roots_101 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xffccffc0ffccffc0ff000000ff000000ffccffc0ffccffc0ff000000ff000000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_103 : Nat := 0xff000000ff000000ff000000ff
def goal_103 : Nat := 0xfafafafae0e0e0e0f0f0f0f000000000fafafafae0e0e0e0f0f0f0f000000000
def roots_103 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_109 : Nat := 0x3333000033330000333300003333
def goal_109 : Nat := 0xfffafffaffa0ffa0f0f0f0f000000000fffafffaffa0ffa0f0f0f0f000000000
def roots_109 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffffaaaacccc0000ffff000000000000ffffaaaacccc0000ffff000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xfffffafaa0a0a0a0fffff0f000000000fffffafaa0a0a0a0fffff0f000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffff00ffccff00ffff0000ff000000ffffff00ffccff00ffff0000ff000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xffecffe0ffecffe0ff000000ff000000ffecffe0ffecffe0ff000000ff000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xfffafffaffe0ffe0f0f0f0f000000000fffafffaffe0ffe0f0f0f0f000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfffffafaecece0e0fffff0f000000000fffffafaecece0e0fffff0f000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffaaffccff00ffff0000ff000000ffffffaaffccff00ffff0000ff000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffaffa0ffa0fffff0f0ff000000fffffffaffa0ffa0fffff0f0ff000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffff0ffccffc0fffff0f0ff000000fffffff0ffccffc0fffff0f0ff000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffaffecffe0fffff0f0ff000000fffffffaffecffe0fffff0f0ff000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_90
def pairsG : List (Nat × Nat) := [(8, 24), (8, 72), (10, 26), (10, 74), (16, 24), (18, 26), (18, 82), (64, 72), (66, 74), (66, 82), (80, 82), (80, 88)]
def r1sG : List Nat := [8, 8, 10, 10, 16, 18, 18, 64, 66, 66, 80, 80]
def r2sG : List Nat := [24, 72, 26, 74, 24, 26, 82, 72, 74, 82, 82, 88]
def mpG : Nat := 0xfff
def pool6G : List Nat := [19835271661592, 72611024476232]
def xsM : List Nat := roots_90.map (· &&& dom_90)
def goalM : Nat := goal_90 &&& dom_90
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x7723a8c5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0000000000000a0a000140014000000000014001402020202000000000202020250505050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 91 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc7000f36cf80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe759bf76cfca
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_90 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_90 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_90 == dom_90) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_90 goalM u ys) : RunD dom_90 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_90 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_90 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_90 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_90 roots_90 goal_90 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_90 goal_90 := by
    have h0 : isConstB dom_90 goal_90 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_90

theorem low_90 : Lower dom_90 roots_90 goal_90 5 := S_90.noCircuit

namespace S_101
def pairsG : List (Nat × Nat) := [(4, 36), (5, 37), (5, 69), (32, 36), (33, 37), (33, 97), (65, 69), (65, 97), (68, 69), (68, 100), (96, 97), (96, 100)]
def r1sG : List Nat := [4, 5, 5, 32, 33, 33, 65, 65, 68, 68, 96, 96]
def r2sG : List Nat := [36, 37, 69, 36, 37, 97, 69, 97, 69, 100, 97, 100]
def mpG : Nat := 0xfff
def pool6G : List Nat := [36306455446820]
def xsM : List Nat := roots_101.map (· &&& dom_101)
def goalM : Nat := goal_101 &&& dom_101
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xab8163f7
  | 4, 0 => 0xcea8a4f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x22000000220000002200000022cc000000cc00000000000000033000000000000003300000000c0000000c0000000c0000000c22000000220000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x4634
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 102 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf6fc0c383070c0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5f6fe4ebbb5f5e4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_101 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_101 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa, 63)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa, 63)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_101 == dom_101) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_101 goalM u ys) : RunD dom_101 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_101 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_101 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_101 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_101 roots_101 goal_101 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_101 goal_101 := by
    have h0 : isConstB dom_101 goal_101 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_101

theorem low_101 : Lower dom_101 roots_101 goal_101 5 := S_101.noCircuit

theorem low_94 : Lower dom_94 roots_94 goal_94 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x505050500000000050505050, 66, 70)] (by decide +kernel) (by decide +kernel) low_90

namespace S_103
def pairsG : List (Nat × Nat) := [(4, 36), (5, 37), (5, 69), (6, 38), (6, 70), (7, 39), (7, 71), (32, 36), (33, 37), (33, 97), (34, 38), (35, 39), (35, 99), (65, 69), (65, 97), (66, 70), (67, 71), (67, 99), (68, 69), (68, 70), (68, 100), (96, 97), (96, 100), (98, 99), (98, 102)]
def r1sG : List Nat := [4, 5, 5, 6, 6, 7, 7, 32, 33, 33, 34, 35, 35, 65, 65, 66, 67, 67, 68, 68, 68, 96, 96, 98, 98]
def r2sG : List Nat := [36, 37, 69, 38, 70, 39, 71, 36, 37, 97, 38, 39, 99, 69, 97, 70, 71, 99, 69, 70, 100, 97, 100, 99, 102]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [38514102191396, 108041047712865, 107782797861958, 75056204039749, 73817724888161, 36306489132580]
def xsM : List Nat := roots_103.map (· &&& dom_103)
def goalM : Nat := goal_103 &&& dom_103
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x40b2c588
  | 5, 0 => 0xe925ee85e6b51cbd962600888518bbdb5c52997746a842c90d680e65
  | 6, 0 => 0x57a150e6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc000000cc000000cc000000cc00000000ff00000000000000ffff000000cc000000ff000000ccff000000ff0000000000000000ff00000000000000ff00000000f0000000f0000000f0000000f0aa000000aa000000aa000000aaee000000ee0000000000000000
  | 0, 1 => 0xf0000000f0000000f0000000f55000000550000005500000055aa000000aa0000000000000000ee000000ee000000ee000000ee0000000000000000ff000000ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x371c45327b453274a5329145832715271645532145
  | 6, 0, 0 => 0x327145
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 104 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc1ce3c07f81ffc73ff1ffe000f00fc007001fc06f6cd83e000
  | 0, 1 => 0x1e3ff80fe424c80d800307fefc001fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc5ce3c0368153f7bff7fff254f92fd5d76b7fd4ef6cdaff254
  | 0, 1 => 0xa25200ac424ca9dc9135ffefc000dab
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd37d2538
  | 5, 0 => 0xfcae0d02b8ed292957a150e6105302b2
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 16 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0xf
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_101 roots_101 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_103 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_101 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_103 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_103 goalM u ys) : RunD dom_103 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_103 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_103 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_103 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_103 roots_103 goal_103 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_103 goal_103 := by
    have h0 : isConstB dom_103 goal_103 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_103

theorem low_103 : Lower dom_103 roots_103 goal_103 7 := S_103.noCircuit

theorem low_109 : Lower dom_109 roots_109 goal_109 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3300000033000000330000003300, 64, 72)] (by decide +kernel) (by decide +kernel) low_101

namespace S_115
def pairsG : List (Nat × Nat) := [(16, 48), (17, 49), (18, 50), (18, 82), (19, 51), (19, 83), (32, 48), (33, 49), (33, 97), (34, 50), (35, 51), (35, 99), (65, 97), (66, 82), (67, 83), (67, 99), (80, 82), (80, 112), (81, 83), (81, 113), (96, 97), (96, 112), (98, 99), (98, 114)]
def r1sG : List Nat := [16, 17, 18, 18, 19, 19, 32, 33, 33, 34, 35, 35, 65, 66, 67, 67, 80, 80, 81, 81, 96, 96, 98, 98]
def r2sG : List Nat := [48, 49, 50, 82, 51, 83, 48, 49, 97, 50, 51, 99, 97, 82, 83, 99, 82, 112, 83, 113, 97, 112, 99, 114]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [38565641802288, 73749477011538, 73817927069793]
def xsM : List Nat := roots_115.map (· &&& dom_115)
def goalM : Nat := goal_115 &&& dom_115
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x3e6b0387
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00000000000f000f00000000f0000000f0000000f0000000f0000c000c000c000c000c000c000c000ca000a000a000a000a000a000a000af000f000f000f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 116 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf00fc00f003fc0ee3c0cddb2fff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa9fd7af66ffc5ee3c5cddb2fff928
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_115 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_115 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_115 == dom_115) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_115 goalM u ys) : RunD dom_115 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_115 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_115 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_115 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_115 roots_115 goal_115 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_115 goal_115 := by
    have h0 : isConstB dom_115 goal_115 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_115

theorem low_115 : Lower dom_115 roots_115 goal_115 6 := S_115.noCircuit

theorem low_117 : Lower dom_117 roots_117 goal_117 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x330000003300000033000000330000, 32, 48)] (by decide +kernel) (by decide +kernel) low_101

theorem low_122 : Lower dom_122 roots_122 goal_122 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5050505000000000505050500000000, 16, 48)] (by decide +kernel) (by decide +kernel) low_90

namespace S_95
def pairsG : List (Nat × Nat) := [(5, 69), (6, 70), (7, 71), (8, 24), (8, 72), (9, 25), (9, 73), (10, 26), (10, 74), (11, 27), (11, 75), (12, 28), (12, 76), (13, 29), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (16, 24), (17, 25), (18, 26), (18, 82), (19, 27), (19, 83), (20, 28), (21, 29), (21, 85), (22, 30), (22, 86), (23, 31), (23, 87), (64, 72), (65, 69), (65, 73), (66, 70), (66, 74), (66, 82), (67, 71), (67, 75), (67, 83), (68, 69), (68, 70), (68, 76), (80, 82), (80, 88), (81, 83), (81, 85), (81, 89), (84, 85), (84, 86), (84, 92)]
def r1sG : List Nat := [5, 6, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 18, 18, 19, 19, 20, 21, 21, 22, 22, 23, 23, 64, 65, 65, 66, 66, 66, 67, 67, 67, 68, 68, 68, 80, 80, 81, 81, 81, 84, 84, 84]
def r2sG : List Nat := [69, 70, 71, 24, 72, 25, 73, 26, 74, 27, 75, 28, 76, 29, 77, 30, 78, 31, 79, 24, 25, 26, 82, 27, 83, 28, 29, 85, 30, 86, 31, 87, 72, 69, 73, 70, 74, 82, 71, 75, 83, 69, 70, 76, 82, 88, 83, 85, 89, 85, 86, 92]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [20939095033880, 92648103888198, 92423791646792, 24250514884888]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xfe90c564f614cee4b6d73b30a70abb4d83d52acc755dd7703f142858321c2a842c88a322
  | 7, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000aaaaaaaacccccccc0000000000000000ffff000000000000ffff0000ff00ff0000000000ff00ff00f0f0f0f000000000f0f0f0f0eeeeeeee00000000eeeeeeeecccccccc00000000ccccccccffffffff0000000000000000
  | 0, 1 => 0x333333330000000033333333ffaaffaa00000000ffaaffaa0000ffff000000000000ffffffccffcc00000000ffccffcc0000000000000000ffffffff00ff00ff0000000000ff00fffff0fff000000000fff0fff0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x5437e065d431064317c065b43706a5431765317906584170654370665432106
  | 7, 0, 0 => 0x5431706
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1c1c6cd966665001f800000000ff000fff80000000000007fff8e0e00fe07f8071c1fefdf7e7e7001f8f1e78786fffff00000000
  | 0, 1 => 0xffe070e1878791c1c6cd97fffd00fff0007ffff001f8f1e7fffe00000ffffffffffffffff80007e0e00fe07ffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c3c6cd966665455f8a1450506ff120fffaaaa89289556bffff8e8e4afe07f8077d7fefdf7e7e7455f8f1e78786fffffa9455557
  | 0, 1 => 0xbaa070e187879bebd7dfbffffd00edf00055557d7dfdf7fffffe0000056baaaa86d76aa9400007faedffebfffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x3c38897c
  | 6, 0 => 0xf9cd726adc0183aa981c673a7043c7682045feb608bdcc87
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x39
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_90 roots_90 5 s ws hint
  | 1 => checkCutEntry dom_94 roots_94 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_90 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 9 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_95 goal_95 := by
    have h0 : isConstB dom_95 goal_95 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_95

theorem low_95 : Lower dom_95 roots_95 goal_95 8 := S_95.noCircuit

theorem low_111 : Lower dom_111 roots_111 goal_111 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff000000ff000000ff00, 64, 72)] (by decide +kernel) (by decide +kernel) low_103

theorem low_119 : Lower dom_119 roots_119 goal_119 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff000000ff000000ff0000, 32, 48)] (by decide +kernel) (by decide +kernel) low_103

namespace S_123
def pairsG : List (Nat × Nat) := [(8, 24), (8, 72), (9, 25), (9, 73), (10, 26), (10, 74), (11, 27), (11, 75), (16, 24), (16, 48), (17, 25), (17, 49), (18, 26), (18, 50), (18, 82), (19, 27), (19, 51), (19, 83), (32, 48), (33, 49), (33, 97), (34, 50), (35, 51), (35, 99), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (64, 72), (65, 73), (65, 97), (66, 74), (66, 82), (67, 75), (67, 83), (67, 99), (80, 82), (80, 88), (80, 112), (81, 83), (81, 89), (81, 113), (96, 97), (96, 104), (96, 112), (98, 99), (98, 106), (98, 114)]
def r1sG : List Nat := [8, 8, 9, 9, 10, 10, 11, 11, 16, 16, 17, 17, 18, 18, 18, 19, 19, 19, 32, 33, 33, 34, 35, 35, 40, 40, 41, 41, 42, 42, 43, 43, 64, 65, 65, 66, 66, 67, 67, 67, 80, 80, 80, 81, 81, 81, 96, 96, 96, 98, 98, 98]
def r2sG : List Nat := [24, 72, 25, 73, 26, 74, 27, 75, 24, 48, 25, 49, 26, 50, 82, 27, 51, 83, 48, 49, 97, 50, 51, 99, 56, 104, 57, 105, 58, 106, 59, 107, 72, 73, 97, 74, 82, 75, 83, 99, 82, 88, 112, 83, 89, 113, 97, 104, 112, 99, 106, 114]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [20939095033880, 73852286808161, 21077053419544, 107834874352176, 19972727458072, 89237664975384, 73749609584722]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xd717d1f4cd1a0691c71ce7d4c2852d10a8c1c4c720203355
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cc0c00000c0c00000c0c00000c0c0000f0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f000f000f00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a3030303030303030303030303030303f0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xf0f0f0f0f0f0f0f0000f0f00000f0f00000f0f00000f0fc0c0c0c0c0c0c0c0000000000000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0xb5437265372a065432096584370654362065432106
  | 7, 0, 0 => 0x5437206
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe00f8f0e3f0f0000000003f000fc000fffc000003f000003ff0000000ff0000ff038e6ccdb8ccc1ff070f1c0f0ffffff00000000
  | 0, 1 => 0xfffffffffc0fffffc00ffe00f80000000003fe6ccdbffcc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe09f8f0e3f0f0809505063f050fe484fffd2a0093f50556fff554922bff0095ff278e6ccdb8ccc1f6070f1c0f0ffffffaa9240aa
  | 0, 1 => 0x556dbf556c0afaa9000aae09f8a08240a0b7ff6ddffffdd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 12 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xbd8c1d77
  | 6, 0 => 0xff2fb71de8ecd955df0605d77dacd9be6f0ff18f60d528e8569c0c2d41e4e9c037f61ac400801e3f
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x85929
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_90 roots_90 5 s ws hint
  | 1 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 2 => checkCutEntry dom_115 roots_115 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_90 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_123 goal_123 := by
    have h0 : isConstB dom_123 goal_123 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_123

theorem low_123 : Lower dom_123 roots_123 goal_123 8 := S_123.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(4, 36), (5, 37), (5, 69), (8, 24), (8, 72), (9, 25), (9, 73), (12, 28), (12, 44), (12, 76), (13, 29), (13, 45), (13, 77), (16, 24), (16, 48), (17, 25), (17, 49), (20, 28), (20, 52), (21, 29), (21, 53), (21, 85), (32, 36), (32, 48), (33, 37), (33, 49), (33, 97), (40, 44), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (64, 72), (65, 69), (65, 73), (65, 97), (68, 69), (68, 76), (68, 100), (80, 88), (80, 112), (81, 85), (81, 89), (81, 113), (84, 85), (84, 92), (84, 116), (96, 97), (96, 100), (96, 104), (96, 112)]
def r1sG : List Nat := [4, 5, 5, 8, 8, 9, 9, 12, 12, 12, 13, 13, 13, 16, 16, 17, 17, 20, 20, 21, 21, 21, 32, 32, 33, 33, 33, 40, 40, 40, 41, 41, 41, 64, 65, 65, 65, 68, 68, 68, 80, 80, 81, 81, 81, 84, 84, 84, 96, 96, 96, 96]
def r2sG : List Nat := [36, 37, 69, 24, 72, 25, 73, 28, 44, 76, 29, 45, 77, 24, 48, 25, 49, 28, 52, 29, 53, 85, 36, 48, 37, 49, 97, 44, 56, 104, 45, 57, 105, 72, 69, 73, 97, 69, 76, 100, 88, 112, 85, 89, 113, 85, 92, 116, 97, 100, 104, 112]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [45170391521328, 89238150852632, 45137174802468, 89116633274440, 13556532129816, 89116969018437]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xce189fc0ab927ca773bf584e5c549113328aca9e
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0e2222222222222220000000000000000cccccccc00000000cccccccc000000033330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc030303030303030303030303030303030444444444444444444444444444444473333333333333330000000000000000
  | 0, 1 => 0x3333333300000000333333330000000000000000ccccccccccccccce2222222222222222222222222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x4328a069543286543870654320665432106
  | 7, 0, 0 => 0x5432806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf1f1fffc1e07801c1c00000000f0001ffc000000ff00003fe00000001f8001ff80e0e0003e1f87fe3e238c66399ffffe00000000
  | 0, 1 => 0xfffe003fffff00001ffffffff01c1dc7399c66
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd1b1bb681e07813c3d04201044f9291ffd549038ff0092bfe4a84494bf80abff82e4e4497e1f87ec3c238c66399fffff24201254
  | 0, 1 => 0x6d6e002ab6fc00000dbdfedab13c3dc7399c66
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xd61221bdc3e03a508b63455020e0c8c4
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x8
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 1 => checkCutEntry dom_109 roots_109 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 5 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_125 goal_125 := by
    have h0 : isConstB dom_125 goal_125 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_125

theorem low_125 : Lower dom_125 roots_125 goal_125 8 := S_125.noCircuit

theorem low_126 : Lower dom_126 roots_126 goal_126 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50505050505050505050505050505050, 32, 36)] (by decide +kernel) (by decide +kernel) low_122

namespace S_127
def pairsG : List (Nat × Nat) := [(4, 36), (5, 37), (5, 69), (6, 38), (6, 70), (7, 39), (7, 71), (8, 24), (8, 72), (9, 25), (9, 73), (10, 26), (10, 74), (11, 27), (11, 75), (12, 28), (12, 44), (12, 76), (13, 29), (13, 45), (13, 77), (14, 30), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 24), (16, 48), (17, 25), (17, 49), (18, 26), (18, 50), (18, 82), (19, 27), (19, 51), (19, 83), (20, 28), (20, 52), (21, 29), (21, 53), (21, 85), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (32, 36), (32, 48), (33, 37), (33, 49), (33, 97), (34, 38), (34, 50), (35, 39), (35, 51), (35, 99), (40, 44), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (64, 72), (65, 69), (65, 73), (65, 97), (66, 70), (66, 74), (66, 82), (67, 71), (67, 75), (67, 83), (67, 99), (68, 69), (68, 70), (68, 76), (68, 100), (80, 82), (80, 88), (80, 112), (81, 83), (81, 85), (81, 89), (81, 113), (84, 85), (84, 86), (84, 92), (84, 116), (96, 97), (96, 100), (96, 104), (96, 112), (98, 99), (98, 102), (98, 106), (98, 114)]
def r1sG : List Nat := [4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 23, 32, 32, 33, 33, 33, 34, 34, 35, 35, 35, 40, 40, 40, 41, 41, 41, 42, 42, 42, 43, 43, 43, 64, 65, 65, 65, 66, 66, 66, 67, 67, 67, 67, 68, 68, 68, 68, 80, 80, 80, 81, 81, 81, 81, 84, 84, 84, 84, 96, 96, 96, 96, 98, 98, 98, 98]
def r2sG : List Nat := [36, 37, 69, 38, 70, 39, 71, 24, 72, 25, 73, 26, 74, 27, 75, 28, 44, 76, 29, 45, 77, 30, 46, 78, 31, 47, 79, 24, 48, 25, 49, 26, 50, 82, 27, 51, 83, 28, 52, 29, 53, 85, 30, 54, 86, 31, 55, 87, 36, 48, 37, 49, 97, 38, 50, 39, 51, 99, 44, 56, 104, 45, 57, 105, 46, 58, 106, 47, 59, 107, 72, 69, 73, 97, 70, 74, 82, 71, 75, 83, 99, 69, 70, 76, 100, 82, 88, 112, 83, 85, 89, 113, 85, 86, 92, 116, 97, 100, 104, 112, 99, 102, 106, 114]
def mpG : Nat := 0xffffffffffffffffffffffffff
def pool6G : List Nat := [47378038265904, 92648390075461, 89116666894920, 89237664975384, 108041316148321, 107851649914962, 46240748356900, 92419496679752, 107852054221362, 107817291818054, 45136941893156, 73732094826569, 25354321479960, 73766757537874, 13556046318360, 47344787992612, 47379435237400, 38582821799460]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 1
  | 6 => 20
  | 7 => 386
  | 8 => 383
  | 9 => 36
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd9b4bba6
  | 6, 0 => 0xfe699096eecffb42ecd76bbdea8a11d8d9fd1e4abc4066caaf0ec45dac519bb1a9789888a687780a9b8e10448bc08cd08b72df236cb94d8453c6665a4a53f7a92ed562e40a68f0980881ea6a06bf438a
  | 7, 0 => 0x2899f5ac289969d0283e128925fe02b4251ff9a024fefc2623daaaca2337d4dd21fc0c0b21b89a8620d9dab3208cfc252039438d1e4bb9171e0eed781d8ba0af1cadccc41c1b4f211c0f84c21be5404a19e1f3a1195324bb190d62d61874ded0179f56e0175808f015e1007b152e3375143cdd4213b5581413a6197213525e14132f3bae12d1ff7e119c0c82110d86001092fa650fb83edd0f5ad0bb0f4dab8f0f2a234b0eda3acc0d943bdc0ca2e5a90ba052fb0b5267ab0b37ca880a8682730a6e173a0a35e04f0a03363809e9056909928d3a0857419007b3f6a507a8ba9d05d95f5205cd0c79044817e302bd11b102af43b6029be8b6017b855d0099c770
  | 7, 1 => 0x528bda6c5263eb31503ee00550196fce4f9b58fd4f3155844ee0a3f94d8ac0554d5727714c83a5fa4b94d3bc4b5bdbda4ad4bf8d4a77870c498c6bec48eba98648471d16472ee203472c79c246250cd2446036eb434e2aa44311732d428bfec142870bdb41f812fb41d1236f3e7ea2cb3d3953f53cc63f523b869eb03af7f12a398ac868390ddb2c38128bbe377e35a036ae2358369a158a3652973f35a9362d34f5a8ff3462df5a33f944ca33d4889233c743073313e5fc318c0804300cc5472fbed9f72fa77c282f001df12ea2529b2e17c79a2dfeff862de73c532de1a7bd2cc663a72cb0f75e2b6264c42adb17f52a79db8b2a23f4e028e7344628b48a2f
  | 7, 2 => 0x78af36c178a437e77897571877f5cd54771fa4c476f2570574f0820b73a2ad4572e9199271809d0170e818fb708c04e0705bd5bb6e9fc14b6e93a4626de78ef06cf638bd6c5f0b096c1996f76b1610486b12ba7569be3a4968f20d4768bd1510685cccf866e9484066e9167166028f3c65d1794365b6965d6546d6d464c51370636e1bed630a18df62d1bbfe61f7da52612176f46119dcfd61072352602730d05ff310fc5ef28c9d5ea0f0055e0501665ddd5f045d448e255beaa7ec5b7021465b5bdba75af9d14a5a25d20559fde2ca59b6305d59936b9e595a8fb55821f3d6577cac4656b3e7e0566cd1dc55b14de654c5c3a154afdd6d5442c47554101a5e
  | 7, 3 => 0xab739c09ab4cffe7ab40f1f2aac1d3c5a8d2cb49a8b21a30a865ba7da8069e47a7beda6da736751fa67bea5ba5f12649a4cb275da3d9a470a17419bfa0ba5741a08d7b9ca03607f49f07a1fc9ef5815a9e522e459d1992669cc20a7c9c6c5b109aff38ec994f0535993a63059907b8ee9805368397e19724975b89c19743c1999564ff67937ccbb892ce3a7a9254013c91fd4738919a97cf9162ab09908c724c8f5a87fa8f5371058ec5d16a8d32f1478b4ea12b898c180c875bae168746381b86a6bff68654e1e882c7909580dbab627fdbfd9b7f6643967d31c4957caee35a7c8e66227c4de4f57bd4fcb57b2246947b0c71ee7af6e92c7a6f463679f31e18
  | 7, 4 => 0xcd9d19fccd2dcdf1cc8bc1fbcc88d239cc669e25cc478247cc3dd6abcc15e770cb214f4fca63322bc994b0ecc945605bc93799a9c65ac91bc5ab5ab7c57678aac56630fac53386e3c5219c52c5186684c4cca68cc4a27a40c465a25dc3eaac78c38757b6c3246cf4c2b11c0dc2317474c18604b2c17e92afbff03c62bfee87bcbfdc2143bea16afebdcc3961bda6d551bd67066dbcb84041bbc3745aba28d21aba2102eeb94cd0e8b89a4bd5b846c6edb77241e9b739b4d9b6a0808bb6783b91b5f12616b4b86120b3bfe351b2e6f780b2df2d80b2b73e45b25f9167b1ea7882b08b6749b04626c0afa095e0af7c2f46af6debc9aee092f6adf88a58ac2d1129
  | 7, 5 => 0xfedbd66ffed01455fd3b8b21fc09642efbccd141fb9fd784f93ef24ef8e7fe4bf884a177f7cea0c2f7c4f1aef7aedcd5f6be1b59f51b9b1bf4df953bf49329d8f430bb52f0b3f493effe0a6fefb97255eecfa477ee163b0aee0f2c2aedb1d2a7ec1a55b1eb7388ebeac73b67ea0dd1fae9d2a346e984d8d0e95de944e8e7526de8b96856e76f26d8e6caf838e5fd3d0de5abbc3ae3a2571ce2a40986e13c0a65e02fe6a6de770fafde50faa1de297fe9dd1950dedc198727d9541a87d92a8695d8a81123d74b9fccd723b091d66a4724d5221d85d512fa53d4918872d40d082cd28a48fcd111d838d10a9143d0af28cfd0463fbbd045cd86cfe00e55cfb91ec9
  | 7, 6 => 0xffdf9f6aff68985b
  | 8, 0 => 0x2227758f21fceae321f21be5213adaef20d53b2f20d44a151f62a8161e4504de1e1f0c7f1de9b2d51d6b14241cf51ab41cca14431ca7503e1c92f1f71b7a5e6c1afe2ed51ab0bdc01a8a871e1a69146e1a3c9bce19056fde18f69717179e9253177f261c155b231b14d8760713e066d313e03d4013b9b2991398ef5013525e1413172ba7127e084311afeca811aa665d1147512f1134d98b10cf47f7100673930fd78a7a0fc3b1df0f5b4b4d0f3ad1d20d7d6c860c5d09e50a7b81a90a6e173a0a4627ff0a2c156508f35af207e8d25007c4f17b072f7f9a06f85203069910f806313f63048b09aa03adfa42030285c302b2e7c0029f3d03009a68d50061b503
  | 8, 1 => 0x528778155214412e4fd860234f3dc68f4f23b3f54ef8d9b44ddd2f934c197ce34beff0934bc1e32f4982a83a485d335647aa86504747e7a84729fcca460f732745c4a49d454ab35b451b37f94464ac9d4210a9cf416b83fa4129e34b411db98440bb73743fb6052e3ea9d6383e70b6583db6d5af3bef7fd43b6203c23b20111c3ac2405438bf936638b59803379bce5137839df33758d8c1351f28e73415ef49340a2dc333fa8a6f330fd5ca2efb36e42ecb0af82de250752d9c2f0a2c75d4d22c05ae5b2b61d0852b1fd4852adb030f2a4383fa28f77bf628a0c1f2283e12892770017727335ae82629e4ba25eb3ab625050bbd24582c84242898c8224ab559
  | 8, 2 => 0x7a915ed179eac4a479478440781bbe887718055975ae762f75a33844751a8a697433b9e774202eff73f2d57473d65445739aba4d733d97b7705be07b6e99fac66def1a866ddf9bf86db13d6a6c53776b6c3fb0cc6c2af9786b35032c6aad1ab569f47773670c27f966e9ba7566849277632f3cb5632cf89862e1516562df2e226256236e61c4ca0961aab76f612176f460de9ed75fe8db155fcb7c025f09e6af5ec4e5225e76f40d5e2929975df314645d220a4f5cf92bd15c19f3645c09abb45bd7019d5bbbe13e5b104e755a3189ca5a2ad2705a10bfd658afec9557f54dac56dcfc7456bc14ea561caa3e546fb41b535bbafb52f4ce4052c7434052979231
  | 8, 3 => 0xa2bcd0bba22ad984a11191f4a01ea3699fdffdca9f7083209e3da5289d4346a79cc887c49a1ae87b99f3538198a02c33986b230f9856c76d984cbd8b973ed5bb971d10639676bde995a94f0e9501a0859462b9ff9315886a925af4c5916cbbed904481bd9016997d8f7e85b78f0d1f5a8e158a828d9263128d8d8c8c8d6196138d3fc2168b46ae338af104c38abc432d8a31c0758a2e6d018a2c30a9891d8b73887d9a7e878f7c00869920c38679d8ee863e8dca84554d6183eba4b282b4986e82912c5380bf2f2980761e008059a2528028538a800163fe7e64327c7e439ce07e22d36f7dbe67387cd1c3137caee35a7be06ce07b6994847b4f81ea7b0410d4
  | 8, 4 => 0xd22a196ad08ef8b3cf56029bce21b05ace077de0cd8669b3cd75390ecd3d5fe9ccf611f9cc498e70cb9ed109cb4a5d35cacc134fcaada87dcaa8a944ca78034cca6f605dc954b4f9c6ac745fc5abd254c57678aac50d2899c4c3a943c4852277c3fbbc62c35c2706c31a71ffc2054b3fc1c961a3c1a17268bda79e73bceb6dddba7e2584ba5dd02cba193071b917cd8fb89f86c5b7f3667ab7bcff6cb78bf1b0b6e81122b64c94f2b63c66bbb38388a0b2eae545b2c3d893b1b9b89cafe6373aafb0dd90afb0ccd5af18598aac857047ac0707d9ac03c689abd1ae2fabb93d63aba938e9aaab0016a8fc6209a854886da8249728a7d6ccb2a7325707a437b696
  | 8, 5 => 0xffa59132ff958801ff26a433fe1aa226fcfd74c7fc5a1117fbd7cab9fb820572fb688e2afb443382fa3b72c5f9eda84ff891dd94f7c4f1aef6968bb6f4e5aef1f4d26aa8f4a87c20f2d80fa1f28e22a6f16dda4df0c94cbfef602a22ef463ff4ee5c5056ec02065ceb9a0147e955a311e92f5526e7b46f4be79942e3e6e25abfe548998ee5439b84e4fa4eb6e3e7eb29e3db6be9dffc3c88dfae7212df995cf2df333469deea97d0ded08536dd2676c2db9cc1d4d980a4dad94d664ed92f797bd86244efd76b586dd7575791d744e4e4d6069045d553ab03d544fd3ed513ef94d49761c3d4950c5cd4029aa7d3dcceafd3c2bc15d292fa8ed2353266
  | 9, 0 => 0xf1b3c92fddcd7784d54d50f2d292fa8ecd3d5fe9cbc2a3a1c56e85b2be137c31b777c4cfb398956eb34acaf8abfe9dd5aa83b7faa11191f4904481bd85e9baae7be7163e6aa6156163e0daa35c4f4d0e5c19f364586cdc5d4d8b8bdc4328eb013dd5d1c136c21e2330be63352efa422729b9032425b09a1413753dcd120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000ffffffff00000000ff00ff00ff00ff00ff00ff00ff00ff00ffffffffcccccccc0000000000000000ffffffffff00ff00ffffffffff00ff00ffffffffccccccccffffffff00000000ffff0000ffff0000ffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffaaffaaffaaffaa0000000000000000
  | 0, 1 => 0xffaaffaaffaaffaaffaaffaa00000000ccccccccccccccccccccccccccccccccffffffffffffffff000000000000000000000000ffffffff00000000ffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fcccccccccccccccc00000000000000005555555555555555ffffffffffffffffffccffccffccffcc0000000000000000
  | 0, 2 => 0xffffffffffccffcc0000000000000000ffccffccffccffccaa88aa88aa88aa88aaaaaaaaaaaaaaaa00000000000000000055005500550055ffffffffffffffffaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0cccccccccccccccccc88cc88cc88cc88aaaaaaaaaaaaaaaa5555555555555555ffffffffffffffffffffffff00000000
  | 0, 3 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000ffff0000ffff0000ffff0000ffffffaaffaaffaaffaaffaaffaaff00ff00cccccccccccccccc8888888888888888ffaaffaaffaaffaaffaaffaaffaaffaacccccccccccccccccccccccc00000000fffff0f0fffff0f0fffff0f0fffff0f0ffffffffffffffffffff0000ffff0000
  | 0, 4 => 0xf0f0f0f0f0f0f0f0f0f0f0f0000000005555555555555555555555555555555533333333333333332222222222222222fffff0f0ccccc0c0fffff0f0ccccc0c033333333333333330000000000000000ffffffffccccccccffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ffffffffffccccccccffffffffcccccccc
  | 0, 5 => 0x550055005500550055005500550055ccccccccccccccccccccccccffffffffffaaffaaffaaffaacc88cc88cc88cc8800000000333333330000000033333333ccccccccccccccccffffffffffffffffff55ff55ff55ff55ff55ff55ff55ff55333333333333333333333333333333330000000000000000ffffffffffffffff
  | 0, 6 => 0xffccffccffccffccff00ff00ff00ff00ffffffffff00ff000000000000000000ffaaffaaffaaffaaffa0ffa0ffa0ffa0aaaaaaaaaaaaaaaaffffffffffffffffffccffccffccffccffccffccffccffccfff0fff0fff0fff0fff0fff0fff0fff0ffaaffaaffaaffaaff00ff00ff00ff00ffffffffffffffffaaaaaaaaaaaaaaaa
  | 0, 7 => 0xffaaffaaffaaffaaffffffffffffffffffffffffffccffccffffffffffccffcc00330033003300330033003300330033cccccccccccccccccc00cc00cc00cc00cccccccccccccccccccc0000cccc0000aaaaaaaaaaaaaaaaaaaaaaaa000000000f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaaaaaaaaaaaaa8888888888888888
  | 0, 8 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffccffccffccffccffffffffffffffffffffffffccccccccaaaaaaaa888888880000000000000000aaaaaaaaaaaaaaaa0000000033333333000000000000000033333030333330303333303033333030ccccc0c0ccccc0c0ccccc0c0ccccc0c055555555555555550000000000000000
  | 0, 9 => 0xccccccccccccccccccccffffccccffffff55ff55ff55ff55000000000000000055555555555555555500550055005500ffffffffffccffccffffffff0000000000000000003300330000000000330033ffaaffaaffaaffaaff88ff88ff88ff8833333333333333333030303030303030ccccccccccccccccc0c0c0c0c0c0c0c0
  | 0, 10 => 0xff55ff55ff55ff55ff00ff00ff00ff00ffffffffffccffccffffffffff00ff00aaaaaaaaaaaaaaaaaaaa0000aaaa000000000000000000005555555555555555cccccfcfcccccfcfcccccfcfcccccfcfaaaaaaaaaaaaaaaaaaffaaffaaffaaffff33ff33ff33ff33ff00ff00ff00ff00aaaaaaaaaaaaaaaaaa00aa00aa00aa00
  | 0, 11 => 0xffffffff33333333ffffffff00000000aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccccccccccccccffccffccffccffffffffffffff0000ffffffffffff000055555555555555554444444444444444ff00ff00ff33ff33ff00ff00ff33ff33ffeeffeeffeeffee00000000000000000000000000ff00ff0000000000ff00ff
  | 0, 12 => 0xffffffffffffffffffffffffcccccccc0000000033333333ffffffffffffffff00550055005500550000000000000000cccccccccccccccceeeeeeeeeeeeeeee005500550055005500ff00ff00ff00ffaaaaaaaaaaaaaaaaaa88aa88aa88aa883333333333333333330033003300330033333333333333333333000033330000
  | 0, 13 => 0xff00ff00ff00ff00ff00ffffff00ffffffffffffffccffcccccccccccccccccccccccccccccccccccfcfcfcfcfcfcfcfccccccccccccccccddddddddddddddddffffffffffffffffffaaffaaffaaffaa55555555555555555050505050505050000000003333333300000000ffffffffffaaffaaffaaffaaf0a0f0a0f0a0f0a0
  | 0, 14 => 0xffaaffaaffa0ffa0ffaaffaaffa0ffa0ffffffffffffffffccccccccccccccccf0f0f0f0f0f0f0f0f0f0f0f0ffffffff55555555555555555555555500000000ffffffffccccccccf0f0f0f0c0c0c0c0aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbffffffffccccccccffff0000cccc0000ffffffffffccffccff00ff00ff00ff00
  | 0, 15 => 0x55555555555555555555000055550000ffffffffccccccccff00ff00cc00cc0000330033003300330000000000000000fffff0f0fffff0f00000000000000000aaaaaaaaaaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffff0f0f0f0fffffffff0f0f0f033333333333333333333333300000000
  | 1, 0 => 0xffffffffeeeeeeeeffffffffeeeeeeeefffcfffcfffcfffcfffcfffcfffcfffcfafafafafafafafafafafafafafafafaffffaaaaffffaaaaffffaaaaffffaaaafffffffffffffffff0f0f0f0f0f0f0f0eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffaaaaaaaaffffffffaaaaaaaaffeeffeeffeeffeeffeeffeeffeeffee
  | 1, 1 => 0xffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeef0f0f0f0f0f0f0f0fffffffffffffffffffffffffcfcfcfcfffffffffcfcfcfcffffccccffffccccffffccccffffccccffffffffffff00000000000000000000ffffffffffffffffff00ff00ff00ff0000000000000000000000ffff0000ffff
  | 1, 2 => 0xfffffffffffffffffff0fff0fffffffffff0fff0fffafffafffafffafffafffafffafffa00000f0f00000f0f00000f0f00000f0f00000000000000000f0f0f0f0f0f0f0ffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffff00000000ffffffffffffffffffff0000ffff0000ffffffffffffffff
  | 1, 3 => 0x3333333333333333fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00fefefefefefefefefefefefefefefefeff00ff00ff00ff00ffffffffffffffff000000000000ffff000000000000fffffffffffffffffffffafafafafafafafaffffaaaaffffaaaa0000000000000000
  | 1, 4 => 0xfffffffffffffffffcfcfcfcfcfcfcfcffffffffffaaffaaffffffffffaaffaaeeeeeeeeeeeeeeee0000000000000000fffffcfcfffffcfcfffffcfcfffffcfcffffffffffffccccffffffffffffccccffffffffffffffffffccffccffccffccffffffffffffaaaaffffffffffffaaaa03030303030303030303030303030303
  | 1, 5 => 0xfffffffffffffffffffff0f0fffff0f011111111111111111111111111111111000000000000000000ff00ff00ff00ffffffaaaaffffaaaaffff0000ffff000000005555000055550000555500005555fffffafafffffafafffffafafffffafaffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffcccc
  | 1, 6 => 0xfffffffffffff0f0fffffffffffff0f0eeeeeeeeeeeeeeeeccccccccccccccccfcfcfcfcfcfcfcfc0000000000000000fffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeee
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x4030201005
  | 6, 0, 0 => 0x702060b08156071918060e130d70004070201000a60007020601171560007020601161560014070206010a60003020601130d600070206011200600070206010e11600041002010e0060003070206010060004020f010e0d6000206010c000a6000702060b000a6000907020601086000702060105006
  | 6, 0, 1 => 0x206010c0815600070206011c006000403021b010d600070206011a006
  | 7, 0, 0 => 0x28070206010e2670007061f290b1e0d7000706011f1e0d23700070206012c0d157002b280702061f0b70007022a0601290d70028070206270e1f70007020601260d05700070206011f250d70007240206011f0d7000702061f0b0d2370022070206011f0d7000702010e13210d7002007061f0b1e0d70007180206010a1570007021d06010e0d7
  | 7, 0, 1 => 0x100206010e1f3670007023506010e0d700040702010e2f0d700070601261e0d0a7002b34280702060170003070206010d1570007023306260b0d7002b280706011f1e70007023231010e0d700070206010e30007002820070206011570020070206012f0d7000702060e0b0d00700070206260b0d0a700070206012e1f0d700070206010e2d0d7
  | 7, 0, 2 => 0x70206013a290d70006010e261e0c0d700070206013b0d1570028070206011f1c70007021b06010d05700070206011f000a700280702010e211570028070206010e1370028070206011a1f700070206011a3a0d7000702060e1f390d7002807020601291570007020601292f0d7000702330601380d700070237061f0b0d70034070206010e0d7
  | 7, 0, 3 => 0x702060141260d700021b060e0b0c0d700070206010e0d407003f070206010e0d70034280702060e0b700070206010d000a7002807060e1f0b1e70004030206011f0d7002807022a06010e70007021f0b210d0a7003e070206010d157000702010e3a210d7000206011f3d0c0d700070206013c260d7000702011f210d0570007021b060b0d0a7
  | 7, 0, 4 => 0x20601260c0d0a700070206011f490d7002007023106010d70006011f291e0c0d7000702060148470d7002b280206011f0c70046070206011f0d70028070206010e2f700020e1f0b210c0d700070206011f450d70034070206010e4470034280706010e1e700070206011f0d43700070206011f420d70002061f290b0c0d7000206011f0c0d237
  | 7, 0, 5 => 0x7020601260d08700070206010e0d4e700023706011f0c0d700280702061f0b0a700070206010e4d0d7000702310601290d70028070206010e3a7004c070206011f0d7002b07020601260d700070206011f4b0d70004070231010e0d70028070206011f0570002330601260c0d70007024a06010e0d700000702060108156000206010e0c0d007
  | 7, 0, 6 => 0x2806010e1f1e0c7002b07021b06010d70007020601531f0d70002011f210c0d0a7000702012629210d700070206010e520d70007025106011f0d7002802060e1f0b0c70034280702330601700021b06010c0d0a70007020601500d0a7003428070206010a700280706011f1e0a7002007020126210d70028070233061f0b700070206014f1f0d7
  | 7, 0, 7 => 0x28200702060126700200706011e0d157002807023106010e7000407021b01290d700020601481f0c0d70007020601550d0a70007020601262c0d70056070206011f0d700070206013b550d7000706270e1f1e0d700070206013d0d157002b0702011f210d70007022a010e2f0d70028070206013c1f70034280206010e0c700070206010e54157
  | 7, 0, 8 => 0x702010e3021157000702061f1c0b0d70028070206012629700070601291e0d1570007021b010e580d70007025706010e0d7002b28070206011570007020e0b210d15700070206013029157000702061a1f0b0d70007020601301c15707180206010e130d8002807020601411f7000307020601260d700070206290b0d15700070206010d15237
  | 7, 0, 9 => 0x7023706010d157003407020601290d7000702010e47210d7000007020601000a6002b28070206011f70007021b06012c0d700070206013b260d700070206271f0d0a70028023306011f0c7000702060147290d70007025a06011f0d700280702010e262170007023306011f597000706010e131e0d700280206011f0c0a7003420070206010d7
  | 7, 0, 10 => 0x702060e0b2f0d7002807021b0601297002228070206011f700030702011f210d700070206015d1f0d700280407021b010e70028200702011f2170007021b0601000a7005c030206011f0d700340702010e210d7000307021b06010d700070206010e5b0d7003e07020601260d70028070206011f087000702011f212c0d700282007021b06017
  | 7, 0, 11 => 0x20601290c0d157000706011f1e0d0570028070206010e4770007020601290d40700070206011f0d17700070206011f600d7000702330601130d700280706010e1e157000702061f0b0d05700070201210d0a1570007020601130d0a700280702011f292170020070206010d407005f070206011f0d700070206010e5e0d700280702060e0b157
  | 7, 0, 12 => 0x90702010e210d700070206012f0d0a7000907020601290d7002803070206011f7000410021b010e0d7000206011f1c0c0d7000702330601620d7003428070206010e70002010e210c0d1570007061f0b1e0d0a7000702010e210d407000706010e3a1e0d70028070206011f2c70007020601480d1570007022a06010d0a700070206011f610d7
  | 7, 0, 13 => 0x70206010e630d70007023237011f0d70007023306013a0d700280206010e0c15700283e070206011f70028070206010e407000206010e2f0c0d70007020601263d0d7003f28070206010e700070231060e0b0d700070206013a0d0a70028070206013b1f700280702330601157000702063c1f0b0d700060e1f0b1e0c0d70028070206010a157
  | 7, 0, 14 => 0x67070206011f057002b0702061f0b0d7000233061f0b0c0d70007060126291e0d7002b28070206012670007020e260b210d70066070206011f0d7000928070206010e70002061f0b0c0d0a700070206010e0d6570007020626290b0d70007020601260d23700070206010e1f597002807020601641f70020070601261e0d7004628070206011f7
  | 7, 0, 15 => 0x7021b06290b0d70020070206010d0070007021b06010d23700070206011c0d157000407021b0e0b0d70007023106010d0a7000702370601260d7002007021f0b210d70014070206010e0d7002b34070206010d700070206011a0d157002b0706011f1e0d7000702061f0b0d087002007021b060b0d7000702010e38210d70006011f1e0c0d0a7
  | 7, 1, 0 => 0x706010e301e157002b280702011f21700023106010e0c0d70007020601290d00700280702060e260b70007060e0b1e0d15700070206016c1f0d70007026b06010e007002b2807021b0601700040702010e0d0070007021f290b210d700070206010e6a0d7000702011f210d23700070206011f690d7000206013c1f0c0d70007020601680e0d7
  | 7, 1, 1 => 0x706011f1e2c0d70007027106011f0d70028200702061f0b70002060126290c0d7000706010e471e0d70028070206011f3d700340702060e0b0d70007027006011f0d7000702061f0b2c0d70007026f010e1f0d700280706010e261e700020601411f0c0d700070206016e1f0d70028070206010e38700070206016d1f0d70007020126210d0a7
  | 7, 1, 2 => 0x280702061f290b70028070206011f237003e0407021b010d7002807021b060e0b700342820070206017002b0206011f0c0d70007020f06010e0d70007020601731f0d70028200706011f1e700070206010e720d700070206010d05157000407021b010d0a70002010e26210c0d700340706010e1e0d700030702061f0b0d7000702060148260d7
  | 7, 1, 3 => 0x7023306013015700070206750e1f0d70028070206010e00700070206010e740d700342807020601297000702063b1f0b0d7002807020601260a7000706011e0d0a15700280706011f291e700070233060b0d1570007020601300a157002807020e1f0b217000206011f0c0d087000702060b0d0a15700030706011f1e0d70028070206010e157
  | 7, 1, 4 => 0x7027706010e0d700280206010e260c70006010e1e0c0d157000706010e1e0d4070034070206010d0a7000702330601470d7002807023706011f70002011f29210c0d70007020601761f057003e0702061f0b0d70007020601470d0a7000702060e0b0d407002807023306012670034280702010e21700021b0601290c0d7000702060150290d7
  | 7, 1, 5 => 0x70206271a1f0d70007021b06010e5970010070206010e00700071806010e1f7c700070206010e7b0d70007020601410d15700280702011f210a700090706010e1e0d700340206010e0c0d7002807021b06010a700070206010e7a0d70079030206011f0d7000702060155290d700070206011f780d700070206013c0d157003407023306010d7
  | 7, 1, 6 => 0x70206011f0d7d7000206013b1f0c0d7002b070206010d15700070206011c260d700023306010c0d1570007023306010d40700070206271f290d7002802010e1f210c7002807020601481f700070206011a260d7000206010c0d0a15700070206010d0a40700280206011f290c70028021b06010e0c70028070206010e50700070206011f08157
  | 7, 1, 7 => 0x79071918060e1f0d8000702060113290d700070206013c500d7000706010e381e0d7000702061f0b3d0d700070206010e7f0d7000702067e011f0d7000907023306010d700071902060e130d70020070201210d157002b070206011f0d70007060e260b1e0d70028070206010e557000206010e0c0d4070009070206010d0a700070206010d08157
  | 7, 1, 8 => 0x34070206010e1570007020129210d157
  | 8, 0, 0 => 0x706010e1e0d1570007023206010e0d1580007840206010e260d8003e07023306011f0d80000070206010e3015700000702011f29210d70007020683010e0d158000706010e1f261e0d8002007020601821f0d800000702060e0b0d157008107023306011f0d8000007021b0601290d70007180206010e0d1580020070206010e260d8000702803306011f0d800000407021b010e0d7
  | 8, 0, 1 => 0x7021b060e1f0b0d80007028906010e260d80000070206011f2c0d700070201820e1f210d80007191806010e1f0d8002b070206010e1f0d800070206010e1f880d800023306010e1f0c0d80087070206010e1f0d800070206010e30260d80007190206011f0d0a80000070206010e470d70007021b0601820e0d80007028606010e1f0d800070685010e1f1e0d8000028070206010e267
  | 8, 0, 2 => 0x78b0206010e260d8002007020601301f0d800070206010e1f0d00800190206010e1f0c0d800070206011f260d0a800200702010e1f210d80007020601760e380d800070206010e1f0d8a8000003070206011f0d700002820070206011f7002007021b06010e0d8002007840206011f0d8002810070206010e1f800070206010e1f540d80010070206010e3a0d8000034070206010e0d7
  | 8, 0, 3 => 0x702330685011f0d80007021b06010e300d8000007023306010d1570007020601301f1c0d8008d070206010e1f0d80000280702010e1f217008c20070206011f0d80007023306011f260d80007020685011f0d0a80000070206010d0a157002007028906011f0d8000028070206011f29700070206010e260d40800002807021b06010e70007023206830e1f0d80007840206011f290d8
  | 8, 0, 4 => 0x20070206011f0d058009028070206010e1f800070206010e1f2c0d800078f0206010e1f0d800070206018e0e1f0d800000206010e0c0d15700003e070206011f0d70000070206010e0d407002807020601820e1f80007020601760e0d158000702010e301f210d80020078b0206011f0d80007028906011f290d8005c0702060e1f0b0d8002b28070206011f0d80007020601301f290d8
  | 8, 0, 5 => 0x7028006010e1f0d8000702951b06010e0d800280702060e1f0b0d800070206010e1f940d800021b06010e1f0c0d800070206010e1f930d8002807840206010e1f800070692010e1f1e0d8003428070206010e1f80007180206010e550d8000009070206010e0d70004070206010e0d158002820070206010e1f80091070206010e1f0d8000702068301481f0d80007021b06011f0d0a8
  | 8, 0, 6 => 0x7190206010e0d15800790702010e1f210d8006720070206011f0d800070206010e1f0d988003e070206010e1f0d80079070206011f290d800070206010e1f970d8007907021b06010e0d80096070206010e1f0d8003428070206010e0d8002807028906010e1f800280706010e1f1e0d8005c070206011f0d0a80028070206010e301f80007023306010e0d1580079071902060e1f0d8
  | 8, 0, 7 => 0x7028906013c1f0d80028070206011f0d0a8009e070206010e1f0d800000706010e261e0d70007023206010e260d8009d070206010e1f0d80000070206010e380d7000702069c010e1f0d80007020683010e260d8000702330692011f0d800000702060e260b0d7009b070206010e1f0d80007180206010e260d800070206010e1f9a0d80028078b0206010e1f80007020699010e1f0d8
  | 8, 0, 8 => 0x70206011f0d237000007021b060e0b0d7002879070206010e1f80007180206011f290d80000200706011f1e0d7002007023206011f0d800100706010e1f1e0d8008720070206011f0d8002007020683011f0d800070206010e1f0d368002807023306011f0d80000200702061f0b0d70000070206011f3d0d700100702060e1f0b0d800020692010e1f0c0d8002007180206011f0d8
  | 8, 0, 9 => 0x70283010e1f210d800000706011f291e0d70007023206011f290d800002b28070206011f700a3070206010e1f0d8000007020e1f0b210d7000702a23306011f0d80004070232010e1f0d800a1070206010e1f0d80007020683011f290d80007021b0683010e0d800070206010e1fa00d800280206010e1f0c0d800070206010e1f9f0d80000070206010e0d15700000702061f290b0d7
  | 8, 0, 10 => 0x206010e260c0d700200702060e1f0b0d800070206010e1f0da580010070206011f0d0a800070601820e1f1e0d80007020601760e260d8000007023706011f0d70007a40206010e1f0d80007021b06010e0d008000702010e1f210d15800000702330601260d700070206820e1f0b0d80000070206010e0d00700070206011f290d158000007020601260d0a70007021b06010e0d158
  | 8, 0, 11 => 0x2b28070206010e1f800a6070206010e1f0d800000702011f210d0a7002807020683010e1f8002007020601761f0d80000280702060e1f0b70007026b06010e1f0d8000007021b06010d0a700078402060e1f0b0d8005c070206010e0d1580004070206010e260d8002807180206010e1f800200706010e1f1e0d80020070206011f2c0d8001007023306011f0d8000784020601820e0d8
  | 8, 0, 12 => 0x70201760e1f210d8000706010e301f1e0d800000206011f290c0d70007023306010e260d80000021b06010e0c0d70000070206010e500d70007021b0601760e0d800070206a7010e1f0d80007020692010e0d15800070289060e1f0b0d80028070206010e1f15800003428070206010e700070206010e1f2f0d80000280706010e1f1e7002807023206010e1f8000702060e301f0b0d8
  | 8, 0, 13 => 0x8107021b06010e0d8002007023306011f0d800020601820e1f0c0d80007190206010e260d8008d28070206010e1f8003e20070206011f0d8000702801b06010e0d80007aa0206010e1f0d80028070206010e0d15800a9070206010e1f0d80007a80206010e1f0d80004070206011f290d800078b02060e1f0b0d8000002010e1f210c0d7000702330601821f0d8005c071906010e1f0d8
  | 8, 0, 14 => 0x7028906011f0d0a80007023106010e0d158002007190206011f0d80007ac0206010e0d1580007020601301f0d0a800002807023306011f7001007020683010e1f800810702010e1f210d80028070206010e1f0d800070206010e1f580d800070206010e1fab0d8000028070206011f0a7001007180206010e1f80007840206011f0d0a80081070206011f290d80000070206010e550d7
  | 8, 0, 15 => 0x10070206010e0d15800028906010e1f0c0d80000070206010e260d7002804070206010e1f800790706010e1f1e0d8000206010e301f0c0d80007023106010e1f0d80007190206011f290d80007ac0206010e1f0d80000280206010e1f0c7000702a206010e1f0d800840206010e1f0c0d8000702330601301f0d8002807020601760e1f87907180206010e1f0d9009128070206010e1f8
  | 8, 1, 0 => 0x702010e210d15700070206010e1fae0d80000070206010e130d7002807023306010e1f80007020685011f290d8000702010e1f26210d8000007020601290d1570007021b0685010e0d800070206010e1fad0d8008b0206010e1f0c0d800a320070206011f0d80028070206010e1f44800070206011f26290d80007021b06010e260d8002881070206010e1f8000020070206010d157
  | 8, 1, 1 => 0x7060e1f0b1e0d70007021b06011f290d80007020683010e470d8005c070206010e260d8000007022a06010e0d70007af0206010e1f0d8000407021b010e1f0d8007907023306011f0d8002807190206010e1f80007020601820e0d1580004100206010e1f0d80079070206011f0d0a800071802060e1f0b0d8002007021b06011f0d8009b28070206010e1f800070285010e1f210d8
  | 8, 1, 2 => 0x7180206013b1f0d800a607021b06010e0d8000702069201821f0d8002807020685010e1f8000028070206010e1570007026b1b06010e0d800b1070206010e1f0d80000070206010e2f0d70007840206010e0d1580007b00206010e1f0d80007020692010e260d80090070206010e1f0d80028070206010e1f268000706010e1f1e0d1580020070206010e0d15800070683010e1f1e0d8
  | 8, 1, 3 => 0x70233061f0b0d70007020683011f0d0a80007190206920e1f0d800000702061f0b0d0a7002007020692011f0d80007028906010e0d1580028070206010e260d8000028070206010e1f70000070206010e3a0d70007180206011f0d0a8005c070206011f290d80007021b06010e2f0d800070206010e300d1580034070206010e1f0d8000702b206010e1f0d80000070206011f0d057
  | 8, 1, 4 => 0x2060e1f0b0c0d7002820070206011f0d800070206760e1f0b0d800180206010e1f0c0d8008c070206010e1f0d800078b0206010e0d1580007021b0692010e0d800070206011f0d0a158000719020601411f0d8000702330683011f0d800070206010e1f0db38002807021b06010e1f800000706011f1e0d0a70007023206011f0d0a800070206010e301f0d8000702863306011f0d8
  | 8, 1, 5 => 0x7023106010e0d700070206010e1f0d7c800285c070206010e1f80010070206270e1f0d800070206010e1f0d05800280702010e1f210d80028070206011f290d8002807021b06010e0d800070206010e1f0d40800040702060e1f0b0d8000006010e1f1e0c0d700023206010e1f0c0d800070601760e1f1e0d800020683010e1f0c0d800070292010e1f210d80007023306011f0d158
  | 8, 1, 6 => 0x10070206011a1f0d8000702330601761f0d800000702010e26210d700b5070206010e1f0d800000206011f0c0d0a70007028906010e500d800000702060126290d70007020601b40e1f0d8002807020692010e1f8008107840206010e0d800810706010e1f1e0d800070233060e1f0b0d80007029506010e1f0d800002007020601260d70010070206010e260d80007020601b40e0d158
  | 8, 1, 7 => 0x81070206011f0d0a80000200702011f210d7000702068501820e0d800100702010e1f210d80067070206010e1f0d80000070206011f0d08700020601760e1f0c0d8003e04070206011f0d800002007021b06010d70007020601820e260d80010070206011f290d8001007021b06010e0d80004070206011f0d0a800002b070206011f0d70000023306011f0c0d7
  | 9, 0, 0 => 0x70206010e0d157070206010e1f260d807190206010e1f0d807023306010e1f0d881070206010e1f0d804070206010e1f0d8000206010e1f0c0d707020601760e1f0d80007023306011f0d700070206011f0d0a7070206010e1f0d158000706010e1f1e0d707023206010e1f0d807020683010e1f0d8000702060e1f0b0d707180206010e1f0d8
  | 9, 0, 1 => 0x28070206010e1f707840206010e1f0d820070206010e1f0d807020601820e1f0d8000702010e1f210d700070206011f290d70007021b06010e0d70020070206011f0d710070206010e1f0d800070206010e260d728070206010e1f0d807020692010e1f0d85c070206010e1f0d807021b06010e1f0d800070206010e1f0d707020685010e1f0d8
  | 9, 0, 2 => 0x79070206010e1f0d8078b0206010e1f0d807028906010e1f0d8070206010e301f0d8
  | 10, 0, 0 => 0x70206010e1f0d7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 44
  | 6 => 60
  | 7 => 68
  | 8 => 76
  | 9 => 68
  | 10 => 60
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff0000003fffff000000000000000000003ffc00000007ffff80ff0001fc000000000000000000ff0000003fffff000007ffff80ff0001fc3fffff00000000000000ffe000000000fffff800000000f01e00000000ffe007ff807f000f01e3800000000000000000
  | 0, 1 => 0xf01e3bfff9c000000000000f00001fc3f03e0fc1f87e07878ffffffffc0000000000000000000ffffffc00000ffffffffffffff0fe1ffffffff001ff8007f80f00001fc000000000000000000fff0fe1c7ffffffffffffffffff00001fc000000000000000000
  | 0, 2 => 0xff0001fc000000000000000000f00001fc38e380e01c071c6660000f01e3800000000000000000fff0fe1c7fffffffffffffffff0000000038e39ce380071c0066f00001fc3f0380e01c07e07860000f01e3871c631c6398e39999ffffffffffffff000000000000
  | 0, 3 => 0xf01e3b8e39ce39c671c6666ff001fffffffff000007ffffff000f01e3bfff9c000007ffff80f00001fc380380e01c07006060000f01e3bfff9ce39c67ffffe6f00001fc3f03e000000000000000fffe00000000ffffffff807fffffffffc00000fffff8000000
  | 0, 4 => 0xf01e00000000000000000000fff0fe1c471c631c6398e399990ffffe03c0e01c0380601c060600000000000000fc1f87e000780ffffe03c00000000000000000ff0001fc3fffffffffffffffffffffffffc003fffffff800007fff0001fc3ffffffc1f87e07878
  | 0, 5 => 0xfff0fe1c4000631c6398000019f00001fc3f03e0ffffffffffff000f01e3bf0380e01c07e0786000fffe03c0000003e0781f8787f00001fc3ffffffffffffffffffff0fe1c7ffc631c639fffff990ffffe03c0fc1f03e0781f8787000000003fffffffffffffffff
  | 0, 6 => 0xf00001fc3ffc00000007ffff80ff000000000000000000000000000f01e3bffc00e38007ffffe6000f01e3bffffffffffffffffff00001fc3fffe0fc1f87fffff800f01e003ffc00ffe007ffffff000f01e3bffc00000007ffff80fffffffff8e39ce39c671c6666
  | 0, 7 => 0xf01e3bfffffffffffffffffff0001fc3ffffffc1f87fffff80ffffe03c0001f03e078000007f00001fc3f0000000007e07800f00001fc000000fc1f80000000000f01e3b8e39c000000000000ff0fe1ffffffff000000000000000f01e3b80380e01c07006060
  | 0, 8 => 0xf01e3800000e380071c0066f00001fc3fffffffffffffffffff0001fc38e39ce01c070060600000000038e39ce39c671c666600fffe03c0000000000000000000fffe0000000003e0781f800700000000000000fc1f87e00078fff0fe1c400000000000000000
  | 0, 9 => 0xf00001fc3ffffffc1f87fffffffff0fe1c400000000000000000fff0fe1c471c00000000e39980ff0001fc3fffff00000000000000fffe03c0000003e078000007000f01e3bfff80e01c07ffffe00ffffe03c0000003e0001f8007f00001fc000000fc0007e00078
  | 0, 10 => 0xfff0fe1c7ffc00000007ffff80ff0001fc3fffff000007ffff80000f01e3800000e39c6000000000000000071c631c6398e39999ff0001fffffffffc1f87e07ff8000f01e3b8e3ffffffff1c667f0ffffe03fffc00000007ffff80000f01e3b8e0000000071c6600
  | 0, 11 => 0xfffffe03ffffff000000000000000f01e3bfffffe39c67fffffff00001fc3f03ffffffffe0787fffffe0003ffffffffff8000000fff0fe1c4700601c0380e0181800fffe03fffc0003e07fffff87f00f01ff80000000000000000000ffffffc00000fffff800007f
  | 0, 12 => 0xfffffffffffffffc1f87e0787800fffe03fffffffffffffffffffff0fe1c400000000000000000f00001fc3fe3fcff9fe7fc7e7efff0fe1c4003fffffff800007f000f01e3b8e380e01c071c66600ffffe03c0fc000000001f87800ffffe03c0000003e078000000
  | 0, 13 => 0x3fffff000007ffffffff0001fc3f03e0fc1f87e07878f00001fc3ffffffc1fffe07ff8f00001fc3f1fe3fc7f9fe3f9f9ffffffffffff9ce39c67ffffe6fff0fe1c4000001c6000e3801900fffe03c00000ffffffffffff000f01e3800000e38007ff8066
  | 0, 14 => 0x3fff9ce38007ffffe6ffffffffff03e0fc1f87e0787800f01e00000000fffffffffffffff0fe1c471c63000000000000ff0001fc000000fc0007e00078000f01e3b8ff9fe3fc7f1fe7e7ff0001fc000000fc1f80000000ff0001fc3ffc00000007ffff80
  | 0, 15 => 0xfff0fe1c4000001c6398000000ff0001fc3ffc00000007e078000ffffe03c0000000000000000000fffe00000000000000000000000f01e3bfffffe39fff1c7fe6000f01e3b8e39cfffffffffffffff01e003fffffffe007ff807f0ffffe03c0fc1f000000000000
  | 1, 0 => 0xff0f01ffbfffffff9fe7fc7e7ef0f01ffc3fffe0ffff87ffffff00ff1fe3b8e39cfffc67ffe67f00ffe1e3b8e39cffffff1c6666ffffffffc00000ffe007ff807ff00f01ffbfe3fcff9fe7fc7e7eff0f01e3bfffffe39c671c6666f00f01ffbffffcff9fe7fffffe
  | 1, 1 => 0xfffffffff8e39cffffff1c6666ffffffffffe3fcff9fe7fc7e7e00f01e003ffffffffffffffffffff01ffc3fffffffff87fff87ff0ffe1fc3f03e0ffffffe07878ffffe000000000000000000000fffffffffffc00000007ffff80000000003fffff000007ffffff
  | 1, 2 => 0xfffffffffffffff01e003fffffffe007ffffff00ff1fe3bfff9cfffc67ffffffff0001ffffffff000000007f80000000003fffff001ff8007f80f0f01ffc3f03e0ffff87fff87fff0000003fffffffffffffffff00ffe0003fffffffffffffffff
  | 1, 3 => 0xfc1f03e0781f8787ffffffffffffffffe007ff807fffffffffffffff000007ffff80f0ff1fffbfe3fcffffe7fffe7f000000003fffffffffffffffff00001fffc00000000007fffffffffffffff8e39cfffc67ffe67f00ffe1e3800000000000000000
  | 1, 4 => 0xffffffffff03e0ffff87fff87fff0f01e3bfffffe39c67ffffe6f00f01ff800000000000000000f0fffffc3f03e0fffffffff87fffffe1fc3fffffffffffe07878ffffffffffffe0fc1f87fffff8ffffe1e3bfffffffffff1c66660f0fe003c0fc1f000078000780
  | 1, 5 => 0xffffffffc00000ffffffff807f0ff0fe00401c03006018038181000000000003fffffff800007f00ffe1e3800000fffff8000000ff001e1c471c63000000e3999900ffffe3b8e39cffffffffe67fffffffffffffffe39c671c6666ffffffffff03e0ffffffe07878
  | 1, 6 => 0xfffffe003fffffffffffff807ff00f01ffbf03e0fc1f87e07878f0f01ffc000000000000000000fffffffffffc00ffe007fffffffffffffffffffffffff8000000f0ffe1ffbfe3fcfffffffc7e7e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff8891023fffff49495249002b444448497ffc0024a4afffff80ffa9b5fe249210901204805050ffccd94b7fffff6dedffffffabffa9b5fe3fffffd95b56c9507b88ffe09012494afffff924aa8022f21e248924a5ffe007ff807f555f4bebe49210821004925544
  | 0, 1 => 0x555f4bebffff9cc31846db5566f02125fc3f03e0fc1f87e07878ffffffffe4921092120492555400776efdc00000b6b6adb6ffd4dd0de1db76db5a001ff8007f80f02125fc240200901204805050eee0fc1c5f7def7deffbefbbbbf4656dfd649200901204925550
  | 0, 2 => 0xffedfdff649210901204925550f4656dfd7cf380f09e279e7770111f03e3a08210821004104444aaa0b4141b6def7deffb6daabb111a0322b8e39ce388471c0066f02125fc3f0380f41e87e07870111f03e3a38e738e719c71cccdffffffffffffffdb5b56db557f
  | 0, 3 => 0x111f03e3b8e39ce39c671c666677001f6fedb6b5000006db557f555f4bebffff9ce7bcefffffe6f02125fc3c0380f01e07807070555f4bebffff9ce7bcefffffe6f02125fc3f03e0d81b06c05078aafffeb49b6defffffffffaafffffffffff6db5afffffdb6ffd4
  | 0, 4 => 0x22f21e248924a5db4006db007feee0fc1c471c631c6398e399990fdeda03c0f01c0380601e0706aaa9b4b41b6deffd5fd7e9287b0fdeda03c09010020000120504ffa9b5fe3ffffffdffffedfafbbbbbb7b68003ffdb5b5000007fffa9b5fe3ffffffd5fd7e9787b
  | 0, 5 => 0xaaa0b414000063184310000019f02125fc3f03e0fcbfafe4faf8555f4bebff9390e61c87f27d6400564a01c0000002a028168784f02125fc3f6feffdffffedfafbeee4fc5d7ffc633ce7bfffff990fdeda03c0fc1f03e0781f8787000000001b6def6dedfb6daaab
  | 0, 6 => 0xf4656dfd7ffe00b4b6afffffd0ffccd94b649210000004925500555f4bebfffe94e7b4afffffe6111f03e3bbefffeffdff7deeeff4656dfd7fffe0fcbfaffffff866f65e6dfffca5ffe4afffffff555f4bebfffe10a6b4afffffc4fffffffffcf39cf39e679e7776
  | 0, 7 => 0x555f4bebffffffeffdffffffefffedfdff7ffffffdfffffffffb0b9a920280001f034050000007f02125fc3f0200b41687e07850f02125fc360340fc1f85a07850111f03e3b8e39cc31846184466dd0de1db76db5a001b50005500111f03e3b88390e21c07106464
  | 0, 8 => 0x111f03e3a8a294e390071c4466f4656dfd7fffeffdfffffffffbffa9b5fe3cf39cf11e478870720000000018618c618c630c222200564a01c000000200001205040adeda00806c0f03e0781f8287a02124b41b01e0fc1f87e02878eee0fc1c441000100200821110
  | 0, 9 => 0xf02125fc3f27e5fc1f87e9787beee4fc5d649000100204925510eee0fc1c471c00142288e39990ffedfdff7fffffd95b56db557b00120200800000020000000004555f4bebffff90e6bcafffffe40fdeda03c0b41503e0001f8507f02125fc2d02a0fc1207e05078
  | 0, 10 => 0xeee4fc5d7ffc0034a6afffff90ffedfdff7ffffffdfffffffffb111f03e3b0c318e39c6514664400000000030c630c6198618889f52125ff7f93f0fc1f87e07d78111f03e3b8e3ffebdd771c666f4fdeda4bfffc1026a4afffff84111f03e3b8e210a294271c6644
  | 0, 11 => 0xffdedb03ffffff4b49525b052f111f03e3b9e7bde39c675d666ff02125fc3f03effd5fd7e0787bfffff1923ffffffffffb6daaabeee0fc1c4710601c0380e2191844564a49fffc0026a4afffff84f57f6fffe49210921204925554003326b4800000921200000054
  | 0, 12 => 0xffffffffffffffff5fd7fb7d7f00564a01db6def6fedfb7fafafaaa0b414000000100200000010f02125fc3f63ecfd9fe7ec7a7aaaa0b4140001ef594b5000003b111f03e3b8e390e29c271c66640fdeda03c0fc1002a0281f87840fdeda03c0d81a03e078168784
  | 0, 13 => 0x444448497ffca524a4afffffabffedfdff7f93f0fc1f87f27d78f02125fc3f4beafc1fffe07af8f02125fc3f0fe3fc7f9fe1f8f9ffffffffffff9cf7beeffffff6eee0fc1c4514211c6200e3911900564a01c0000026a4a936af84555f4bebedb694e7b007ffd566
  | 0, 14 => 0x555e4b6bffff9ce7acefffffe6ffffffffff93f0fe1f87f27d7c22f21e248924a5ffe4afffaaffeee0fc1c471c63184310c31119ffa9b5fe2db6b5fd5207e9507b111f03e3b8ef9fe3fc7f1de6e7ffa9b5fe36db5afd5fd5a07850ffedfdff7ffe10b4b6afffffd0
  | 0, 15 => 0xeee0fc1c4618421c6398a29990ffa9b5fe3ffe10b41687e978500b9a9202800010020000000004aafffeb4800000921204920054111f03e3baebdee39dff1c6ee6111f03e3b8e39ce7bcef3ceee6fffa9f26bfffffffe957ff807f0fdeda03c0fc1f0340501b0507
  | 1, 0 => 0xffbfb7ffbfffffffdff7fd7e7ff6f77ffdffffe5ffffafffffff33ff1fe7b9e7bdfffc67ffe67f99ffe3f3baebdeffffff3ceee6ffffffffedb6b5fff207ffd57ff13f27ffbfe3fcff9fe7fc7e7eff9f93e3bfffffebdd775d666ff57f6ffffffffcffbfeffffffe
  | 1, 1 => 0xfffffffffefbdeffffffbefff6fffffffffff3fcff9fe7fe7f7e22f21e249b6defffedffffaafffffbbffebfffffffffd7fff87ff8ffe5fc3f4beaffffffe4faf8fffff192249210921200000000fffffffffffe10b6b6afffffd4000000000924a500000249002b
  | 1, 2 => 0x24a4a924aa80fffedf6fffffffffedffffffff77ff5fefffffbdfffcefffffff5500014b6492100000000055000000000012494a000df8002a80f2f33ffcbf27e5ffff87fff87fff8891023fffff6dedfb6daaab88ffe0901b6deffffffb6daaab
  | 1, 3 => 0x6c0f01e0780d8283fffffffffffffffffb57ffd57ffffffffffffffffffffffffffff3ff3fffbfe7fdffffe7fffe7f444448497ffdef6dedffffffab00000e6dc00000000004925554fffffffffdf7bdfffe67fff77f99ffe3f3a08210921204104444
  | 1, 4 => 0xffffffffffb7f5ffff87fffd7fffdfdbebffffffeffdffffffeff13f27ffa48210921204905454fafffffcbf6feffffffffffafffffff5fe3fffffffffffedfafbfffffffffffff0febfaffffffcfffff3f3bfffffffffff7deeef0d0cc00340d81a000078000780
  | 1, 5 => 0xffffffffffffffffffffffffff0ec0d800401c03006018038181000000000001ef49495000002b99ffe3f3b2cb5afffffd34eec466001c0c451421000000c31119bbfffff7bbefffffffffffeefffffffffffffffffbdf77df777fffffffffffdbfafffffff6fffc
  | 1, 6 => 0xffffffb6bfffffffffffffaafff13f27ffbf83f0fe1f87f07c7cf2f33ffca40200921204925054fffffffffffeb5fff6affffffffffffffffffffffffffffffffff9ffe7ffbfebfefffffffcfefe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 104 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 104 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 182 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 182 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 182 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 182 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 20
  | 7 => 582
  | 8 => 737
  | 9 => 26
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf202f843e8866a4ce7d68e8fdfb83c9fbc546f5fb58ec47ea9ca36baa77c436a8ccbb0b48522f23084c1b2a073afb70061f7da52318c08042dca688f24915a75234f4433164c419410240eed094f2010
  | 7, 0 => 0x193520121931313f18c949bb181c0ca317bf34b4177f261c16d9da46166030cc155b231b1557faf41515ef101513d52b14cb53df137d159a130cb9c812373fbc1218da5a120d0f3e11d316a811949130115b715010d4186210c2f5051090d493105fae6e101631ce0ffd77280facef040f951dac0e657e930e150fb00de4d43d0dac57240c51f0e90c3670f10b6823d50a4627ff09e815d909380fd408ff05a50868d31f07c4f17b076ca8b50703f3cf067b72fa06702c4b0653c13a064eee3f061fa53004c274a204bc7839048b09aa046c56c702f837d302d6b59701f2ab5901d9bbc60187ef96017a7d8201520e1400e3454100bd49f700957acb00173993
  | 7, 1 => 0x2f01caf22e5488252e2d98992df7d7e62d3c4e342cb9b1a42c8e4ecd2c89e7172c2916912b0f830c2aff62512a9d141729e3487529b9032429689b072931c0292907653628f77bf628cc5aa928a985ec28a0c1f228727a44279c0d672792ed332773b8db276fbca3274327e327085b0226bde4b6265d76572604191425fbf88525c8bcd825c1039625b64e9e25b09a14255ab8c623aa15062346bf0422ee6797228d49a2222cbc9921f21be5219409bf214d3cad20d44a1520ae55402086e9f02014f6c61ff036351e7de7211e107f421de9b2d51cf51ab41cbc460c1cb601891caf01861ca7503e1c355ec21bf5e1041bcad3701abab82519f6e381196137c7
  | 7, 2 => 0x4eff78564e13becf4ddd2f934d3882744d00fea84cdeec904cc975b84ca8ccdc4c87408b4bc4016c4afbefe14ad8304c4a2d75e2498803884982a83a48d1af47487f7835487a7262477d641f46007c0b45d98c7f45d30e8d45c7f056459003fa449f38c643c02be14354780642d14849421dfd1941c9edef4141bd054128b85840b38b234062af313f61959f3ea6761b3e06d4c33e02b9c43da1925e3c1464d73b8dcaae3a7944eb399a680e390d6cb537ffac03371bbcba35d2ac59347febe2345d264733a2557d33a1d4ea330fd5ca3293c93d328181fc32607e9c3245056c30ea050630e893b330e2f8b830c1874830be63352f996bda2f3605002f2ce4cc
  | 7, 3 => 0x6e295eb96df680d76def1a866da735336d33b51a6cf2dada6cf2899a6c8448876c6df3a36be9d66b6b7f01cc6b35032c6af397156ac05b686a2a681b6a24140c69fc764669cebe9e680ac8af66e9ba7566cbbb60655ad61764e7d4c5646f49c6642f99e063e0daa3632f3cb5632d337462e1516562ccf2c461109d0b60fd27c860b4ef9f5fd8f5d75fc5e48b5f8e52905f57bf115eeead255ddd122b5d2738d75c8581a55c6f06355c4423e25c19f3645bd7019d5bc1c96e5a3f1ea559a76ea157896fd0577b60b05758950457105f8756996fef55e5f96d5339be9452f5349d529eb81251b27c0b513f5bdf4ff126864ff0fb434fe2b4ad4f794c924f3dc68f
  | 7, 4 => 0x868e9052862eae2a85ab29b3857d0f5785325e8684b352ac847892e484408b86842f35f48418d0d183b5fb248395fa12837e504a836a57f882af60f182649a2081ae02be8159c9f08141899c80b0623380564e05800a23d0800163fe7f16c98d7ebd748f7e77af467e36f1407e0913087d475ee27d2cd0197c51e9927c37ac1e7c23a1f97bf5e21c7b6994847b67c22f7b2df68d7b2d98fc7a4dbe1a79fe75a0798cf91f788830f1787d4dbb780ab2477746b30e7703b2f7768628ac75ae762f75ad6749758906117567283f7446a19b7318b35072fb49e772ba791d72b66a1272b157127261ed7972311bb171e3825271865e3971153f28703e3a6a6f656821
  | 7, 5 => 0xa6b6a45ca5b7b460a5b70c88a5b5c75aa544fc09a53e5d47a4c3c76aa4c2c051a437b696a2d4b0bba2c5ab50a2836283a1bba7cca16d9a7da14e09a6a144e972a13bc272a11191f49f73db939f0c4dd99ee8402f9ee33ce79d94ea5e9d693aad9cde526c9c542b6c9c2486ca9c115c8e9a552cae9a1ae87b99d39a8b98d5e95c981c1dba97e462b797b148d0979656a297558bde9745669a973c9ebe96ec295d9699079e96908a2095faf2c595981966956f33f7950e8f5a9315886a91a06b6c9113a2ba8ff1716e8f58542e8f0d1f5a8eac1c1c8e9086588d6196138d3765298aa6c8a88a9398608a6c67b38a5d4af888de689b87ef607b87e6404787076b23
  | 7, 6 => 0xc1498822c11c134cc07bc497c03691f8becbed58bea24833bd816734bd339cbebcd156aebcd10156bace1b3bbab069ccba9ef381ba80a4a1ba28122bb9ec1687b9094b65b8e1ccfeb89f86c5b7ae08a2b7abe818b7a1f54db78e6097b777c4cfb7599c14b745e89db737dee4b6c626e1b60cddb8b55bb435b4c678f3b4374c41b398956eb374fb76b354735fb34acaf8b30c7f63b288bb04b1d6f7a8b1bad7c1b17be717b12eba5eb03607c1afb0dd90af52cb6aaef18a41ae8de99eae532b4aadc1bc9cacba8340ac5bd2c7ac52b293ac1c9af8abfe9dd5abd1ae2faabf6592aaab4b85aa8b77f5aa8645b2aa1d5a1caa102020a994c2c5a964a337a6f2a527
  | 7, 7 => 0xdebad3e1de8d753adda7b50cdc3d052adc185a64dbef145fdb8828b0db80ec10db57c61adb1fc9e9db126aabdae8fa02da7d8061da208f12d9c529f5d969bdaed9653f2fd8c02ba6d80227a3d7b762f6d7afbafdd79fc674d72631afd6ccf68dd6724d8dd654ba97d633f60ad600ba5dd57f5945d4d97a80d4a27a0dd46a395dd3e96be5d3bf3db6d3984e2ad382c126d227c0c0d1d9204fd168923cd126340dd02833bad01e5080d008803ecfd87c68cf007eb0ce85770ace143b7dcd679067cd3f3d95cd3d5fe9cc731093cad384d9ca78034cc9e741a6c8b17495c8894cafc861f688c84616bcc81f2730c6b0a363c639282cc5c05a0ac47709d4c1609695
  | 7, 8 => 0xfcead502fc792c06fc5a1117fc5978d2fb7b65c8faa106b5faa06856fa6d2ca9f9b12052f9494da8f92eead1f8cfcea7f7361cbcf6a6a6fdf64e45d9f5e99d22f57e4a84f4c76597f4a87c20f494a606f48dc47df3e928d1f3e65ab9f2c866d9f264f621f1ee5b8bf0efa983f0eb88a8f0c94cbff0af8180f06e3af4ef5f6388eefdf988ee763e2eee5c41c7ee1c3b25edc161b4ed853575ed755617ecdf4bdaecd6a87febf8487bebc13645eb5b6847eab87239ea86bbddea43a18ae92f5526e6e25abfe6ac7296e618b202e5d3c32de53cb0e6e4cb9d88e485ba91e45caeaee3d9d697e30f56ece27f78bfe238abade123dac1e0f8803fe02ea024e01c9ac7
  | 7, 9 => 0xffed5e5cfee3b517fed634b2fdacc1effd5d2f32fcef2995
  | 8, 0 => 0x13753dcd13741cbf1363b45d12afea6012859ef012621fea12125046120d0f3e12034bf411f56dd811f2fca410fb98ac0f3fa5900f0eb80d0ebf39420e6e27760e0eabe20e0815b50dd52f760dcb36fc0d35e4690c773f860c51f0e90c0d30c80bfe0a830b15f2c70b0609310abeb7b10ab35a530a944c7d0a7c280e0a79ceff0a39349c0a1fa6d609d68ccf09b19a35092d7b59090539cd084ce4640833f081082f42f207db97c806e1b524068a0226060e483705dedabf0542e9eb053879fc04f8aa7204d9263804c063540449746d03b7b653039fa6b50335e21d033360f9031a46c502c61e3b025d084f01dbcf08011ae94c00ddf2a30028e6e600274461
  | 8, 1 => 0x2dbc729b2d8fa4172d85324f2d3767d92c76797b2c54b4db2b7606152b6276682a92cbe42a709c152a134ad92a03bd0c29c1469029b90324299e18fb298a64c92946da27292cd5a028e43b1e28c93b4a281f543527b71d7426e82b0126e769e82603f20d25b09a14254a64ef24ebbc0224b741472406283b23d66c0123ba19b02337f35b22cbe4a522a83ace227957f7209f6777206ccf5c1f598dcd1f233dd11e6c691a1dedaf2f1d6cc1251d29cf891c726da01c4f9d401bfa5e071b2c93f61b23c1681ab270b819d9378519cec22119adf7131953212018d249fc17beeb921795e897168f19c115ecdf7b15d5932115c9f8f41526407d14e4c63813d5d671
  | 8, 2 => 0x4127055140fbaa5140c7e70740c24e17404f1c0b404bf1994004bb263f96d4a93f3c68383f2081f13ef803273e95daab3dd5d1c13d64d1663d5b38783d4653de3d421e443d0801793cecc7523ceb48163c82caf53c5a87423ab903833a5d6d8d39d18c613958a0f3394fb8b438e13390375cae6737599ab236c21e2336b8da2f3674907336703f8936650291360eea82360b2631357b3705353ad8eb3517af4534f24128343d60ba3380ffa732f7a62632a3cb59326090e2321af59831e4c1ee31caa44b316461b03157935130f8a76830be6335307e3de22f6adf782efa42272ee480802eaf12402eada9342e8161812e5ad0f42e4d59812e33970b2dc2dfc4
  | 8, 3 => 0x5a659f5159e3bf54586cdc5d57fb0ff15709eed657071c3856f6dacc56cab36255ca6f1f5531749d54faa4b654acda40548865cf547a381d53f2a6e153a138d553166aa953064a7252d9dbb35288adbf5259d3f651e8ca485169f3c250a5f51e4fb656414f47666b4ea4dd984d8b8bdc4d60ad1d4d1f0d0a4c976bcf4b8bd0864b7de2204b1a6c944a558d764999d4f848f2133348c49ed048812873487a726248262bfc47b97a1f479eb2bf475dbbe84750e8494732c7a14719203d4674aa7a46710d2044fac76444bce07c44a1f91244542e9c43ce3f714328eb0142a966054273a13c426ce24241cdcf1041bf3ebf41bedf3841a5e610416d3a7641579f7d
  | 8, 4 => 0x6efb5b9c6ecbe70b6e9f6f316e6019a66dc9ac696dbc6b376d7021b16d097f346ce1db266ccba2d86be59fe46bdfc9916b6945db6aa615616a971b2969a020e96992b6f76990f250698745fb694327da6905f1de68f2e2c1687be4eb686b79bd6820446d67fd978d67c383356673a3f36633c4bb65a9e55465a3f96a658d4dec6589e6d0653f8376650d018564ea79b1640b0b2163e0daa36341849a62e4a824623d59bb61f6fab761ef8f4561cbcfb8619d587e6176ff93615fcb71615cecf961437d3a611f4c9560b4fdac5faa0f485f0070025e46c38d5e10b92b5df356535ccd19515c4f4d0e5b9300ff5b642e405b5f44915abc8ed05ab1743c5aa36222
  | 8, 5 => 0x7fd0a08c7f4e6f717f3218677ee8f9c37ee18e567edfe1557eb1fcf27e66cd0b7e1902957df89e587d7af2fe7d4fed507c5b23ec7c5139427bf5a68f7be7163e7be224367ba151157b9511f57b34b1e67b0689127adff66a7a7d51517a72d5957a4a86af79fcbc3979eed83c79e8677d796de2c77922f37978dc266778cb407b78bbf1df789c2ad677a9b5ef7761408c775fe21d7703944876f5200b76ccd5727610422375835276757993917506df3b748f851c744b2fc67432ac4a73f5bfea73ce2ab673c806ee72b08f16726882b6723112c271e3484c716e180b712eded370c409cc709f29e06ffb47d66ffad12e6ff842d26fefbffa6fe72bac6fe334a9
  | 8, 6 => 0x971b78fa971576b396d0746a96c7ac3d96bfd52d95dafd7595beaa3695a5e40293ef512a93ed392e92e0a5cc92b76c1d9292db56924c0e4492271bc392251e769222e770919acc2290bdf7528f7b7f1a8e8a72468e6174548dbb17a38d7050208cf9d90f8cac0e998ca08ee28c564a1f8bfe1f158bf9ac1f8bd5dd3d8b313f378a80765f8a5c00318a59084f890870db88d05816887fc317879fc4ff873e4523873abcfc86ca8c49862c0e7885f394f385e9baae855fe1768552cf1784c7ef06848e7339847d64f584515c628418d0d183a7510f8379858d8335bccb82bdd06b81a96b4a81825f168162dfe3814eb243813494a080f86743805cdfa17fe33ba2
  | 8, 7 => 0xb12b8a76b0ba412eaf890e33ae42d19aadb40031ad2b887fac905a35abfe9dd5aba72f48ab8343f3ab2c30bbaa83b7faaa179779a9dcb0daa9167427a87d0737a7b45779a787170ba7451c10a6c36e48a69ea38aa6132c8fa4c972f6a4a1cf37a46d1040a3a5a005a31aba40a2dc573ea2856c09a250b03aa1f93924a1227608a0996627a08a9f8fa0580e3aa02f27be9f9d36f59f665d639f1e214a9f0c4dd99ee876949e7fde839e57715f9e2ebeaa9d99e6009d7dd3be9d74f3089d5b548d9d1eedb49cf57c319c702a6a9c2db8489b53d3019b2729919b2579739af4a6149a6fb1559a2e810c9a24df7599e605dd99a889eb9980045f9953801d980b9786
  | 8, 8 => 0xc56e85b2c541960cc4fea445c404d970c401c7bcc3c94e1ec3b2d527c397ce49c2f82f95c2838668c25b793ec24a4dcbc1c7c6d9c1b2fdc6c188a4c0c11ea7c2c05ae385c01f313fbf604b5fbf203be4bf043721beaa9bedbe9151c1be46a967be3cff8dbe137c31bdbf2075bd29a123bca76cc7bc61b383bbfe3380bbe65413bb314856baf6b536bac7e909bac266c8ba6412eab9b6b765b94a71c2b91526ddb8fca74cb8df237ab8c5c946b8a6039ab893fc46b777c4cfb7304f88b6c6f64cb6b9fdb8b6b87180b5f3d32ab54ee1f2b5416367b3a73663b398956eb36f1e86b359fd8cb34acaf8b2fefee4b2f317fab288bb04b1c03c6db1b07a29b1835a13
  | 8, 9 => 0xdfb16006df7e4a35df752a01df632782dec9a6b6de2301cdddcd7784dcdb46dbdcae7700dbadbba2dba8f6f6dba22175db8f2f5ddb22e5a3da40aaa2da3e4308da3bba91d9ce1a0cd8a058a1d85dc771d7e537bfd7db7475d7cb2525d7a55292d70629ebd702bf77d6d9413cd64c5e49d5a17579d56e1b5dd54d50f2d4555e61d4289873d3770f2dd3360f72d303e22ad2ef6187d2ef3c3dd20732cdd170931fd051f780cfa4eee7cf7e006acf539ec1cf2bfc21cee4c0d7cdfdc547cd087d4bccaea0ebcbf8a2e1cbc2a3a1cb510693cb4cccc0cb1b126ccaff024aca247a61c93813c2c88e04d1c8056c20c7b2b977c78ef939c749d4ecc712a95cc6961c3b
  | 8, 10 => 0xf3e99500f3b5d1abf39a63bcf3481209f2d2750bf2becd6af2a17b2cf284aa95f2721ab8f2355aabf1c13b9ff1b3c92ff1585dc2f1551f9cf11ca230f110d2ecf0ca0198f08bbb4af07ed1b1f06af465f023cf4bf02010b5ef56e089ee4e9137ed4cb68ced407379ed235708ec628b55ec49cb77eb6e52dfeb693e5beb387d72eada512aea6b2033ea52f08fe9ece1f0e9c11186e9b0e5b2e98d012ee90c618ae8518078e7919837e7484ecae682d354e646e807e5b9d19ce5b3348ae4f1973be4ee52bee48b24f7e4491768e39c45fae2b31bb3e2a438f4e28d7487e2699555e1daa23be1b418c1e18cd7c5e11b01c6e052c65fe04b7191e02ff8c6dff6d8e6
  | 8, 11 => 0xff11ddb5fea82cddfdcbb131fdae81a5fd7c02acfc9a46a4fc481500fbfa4a8afbb7c077fbb07c3ffb8c9ad2fb7f6cb6fb10db2cfad91c3efa8ae9a3fa15893bf98822def98187cef9305a69f8213c27f7e6f7f4f7a2ccccf7705476f6b1a46cf5fca222f5d284e5f589f083f50052a3f4ea3e47f4d53b27f4ae1d67f4873ac1f3f7ad9d
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47dec9a6b6cd087d4bc2f82f95b2f317faac905a35aa179779a31aba409222e7707b9511f56992b6f7475dbbe83f2081f13d421e44343d60ba31caa44b2eaf12402a92cbe4227957f719d9378515d5932112859ef00542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1c20c00008400006088300014108000142060004840400a0084000161010000000a000584000000003800541060001420e00000028000a0838000000000014200000000080003081800000010000000c0001841c004088380000009000202041415080000000021501420028020406004004082028101e5081201
  | 1 => 0x10a20e00050418008288400105100000242000004841800030830000a1060028820c0005841c000a0808000610140a1240e00008420002a0800000e1070018a2060014040c00050840000000b0002c20c0000840c00a0083000021060001c20200028404000a080000101030029020c0031041c000000400140101
  | 2 => 0x18a2100010441800648800000e108001822100041040c00a2080001051070028820e0042441c00a2084000801060002c210003144180060883801401070020020e0004841c004088080002107002802000004840c0000001800541080000001800048420002a083800061080000c2000003840c008008180002101
  | 3 => 0xe100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0xe103830818006041000508102030400080
  | 7, 0 => 0x2054f1d386cd193048b8b2c28a941c4c9111c4078e1c3460b1420488
  | 7, 1 => 0x5a54a9e403062c566952924a12a73485325481d1a24284c203e2cd92
  | 7, 2 => 0x483ce8c5641734249928f7059b906cd460b6a61a3364598b020217ae
  | 7, 3 => 0x4b0a0c0182c7347e5881f3e30a9c4af8227785debc5c55dba72d9cb5
  | 7, 4 => 0x6aad490182e334329490842b0bb2923df9291086278e68a968d16243
  | 7, 5 => 0x7851aa762205ac9ac43c576426163a31a3b965508f1831e10247251a
  | 7, 6 => 0x8e5688e60c5212a11dabe18604219ef4441873a0a54a324bc6220632
  | 7, 7 => 0x642d43518415b52a6908c80a9d0f7640a1e54560380a312c18048b92
  | 7, 8 => 0x3b529802420610a514e3c16fe5b65e94b8e61152b55430aa158f8b0e
  | 7, 9 => 0x26560087449d0c343064e2a945532a988c4368528c7078ace1b35abc
  | 7, 10 => 0x293649e28d464a5e5c40c1690b2c309909824ece3b163891e3ab47d2
  | 7, 11 => 0x2040c151084ac27caa1bc164243180a2a8c2439012a4da926a6ad494
  | 7, 12 => 0x19358901630c128034ba51e464925e9633b5c31ab12a397430abc8c3
  | 7, 13 => 0x80322126248509ac38b1262789259af4f40a0988102440725503483e
  | 7, 14 => 0x18ee5cd1c856586892b8c94f93183aacfca29358b53c7441d9840593
  | 7, 15 => 0x24e4c40109cb972158943214db2d782891c4d65b2f2a39a1b1160421
  | 7, 16 => 0x2b366100b68c0986d4912189c9284a582d378d1d943030b2b6104d18
  | 7, 17 => 0x16ad8c62a2cd42176143fa89cb8ba514f1a2d316486c149348078aae
  | 7, 18 => 0x41eb038612
  | 8, 0 => 0x80eca8b8a2c60c18548266a548121830a8c2a2c43f211e6a1345d913
  | 8, 1 => 0x24624c4216df219230a901884a894a5460c7f4ca8c34f50a516310a1
  | 8, 2 => 0x1890a954d26490bc548059a619492a445a111764b01971b101c31621
  | 8, 3 => 0x24406496b4e4c5202d0a574410922ab082142308bd563041220e060c
  | 8, 4 => 0x2b38c086c949282a329951d7192121248211641f8c58548c42b02d8c
  | 8, 5 => 0x185491d603059142309151650a8c20f462c2a32395164234024d4840
  | 8, 6 => 0x3f347129a2ee0ca631c953a31a0c1854944b6306513c869494232921
  | 8, 7 => 0x212493f5030aa118561902e422a1ac788342084a923c98b95789982d
  | 8, 8 => 0x2040c481832c18862c8111724810569df4c9d4e4bc205443492c083c
  | 8, 9 => 0x3c2cb452a94f882038acc5a42c602ae4a9d177c595105551216424c3
  | 8, 10 => 0x166248b20b0d582641a102430a8c7c557bf142602142305928c30415
  | 8, 11 => 0x342cb2c202c60a124861019005a12c845a7112461e1a410bc9c4058c
  | 8, 12 => 0x4244815be5a48c5a4880b18f0948984890c9b2558c210c65b209c58c
  | 8, 13 => 0x9228809213480c9430626202cb902b246589a2c60b86405924285b10
  | 8, 14 => 0x9021c10185460c7a14a8b31385ad212508c38588132030a9a2a5c5b6
  | 8, 15 => 0x2adaf8c1e48a8b8c41a8b189d0984e545cc2ce88df59250c942d5a49
  | 8, 16 => 0x383c85f2a5051013254212e40a8b9054aa1422c6602040a8c184ac0b
  | 8, 17 => 0x18d460bc0545bb42490b88c4060c2f246122a4858f20329131640597
  | 8, 18 => 0x9230a9b3cd8e2192324cc3e2c58c2a310c97240ea15869d0c2a85892
  | 8, 19 => 0xa48483b422c6306840a0e2a9ac151e849909324831167260b1868831
  | 8, 20 => 0x1848aac98848107ed200c584c7ab92562907649e27144048c10c8860
  | 8, 21 => 0x6a3188c88305db6431a951724612184a29080fa7494e30e2e178063d
  | 8, 22 => 0x763132520284a11939b0c183060c9a4108b210ae1592c06212561fa8
  | 8, 23 => 0x31
  | 9, 0 => 0x60c168508c4230a8c42545952a3080c20564951640810
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_119 roots_119 8 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 2 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 3 => checkCutEntry dom_103 roots_103 7 s ws hint
  | 4 => checkCutEntry dom_115 roots_115 6 s ws hint
  | 5 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 6 => checkCutEntry dom_95 roots_95 8 s ws hint
  | 7 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 8 => checkCutEntry dom_111 roots_111 8 s ws hint
  | 9 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 10 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 11 => checkCutEntry dom_90 roots_90 5 s ws hint
  | 12 => checkCutEntry dom_109 roots_109 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_90 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 20 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 20 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 386 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 384 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 386 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_368 : ∀ i, 368 ≤ i → i < 383 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 368 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 383 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176)))) (range_split (range_split (range_split z8_192 (range_split z8_208 z8_224)) (range_split z8_240 (range_split z8_256 z8_272))) (range_split (range_split z8_288 (range_split z8_304 z8_320)) (range_split z8_336 (range_split z8_352 z8_368)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 36 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 4 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 36 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_127 goal_127 := by
    have h0 : isConstB dom_127 goal_127 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_127

theorem low_127 : Lower dom_127 roots_127 goal_127 11 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (340282366524774680729631158667617239040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = goal_127 &&& dom_127 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_127.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_127 < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = goal_127 &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hncT : ¬ IsConst dom_127 goal_127 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hwsD
  have hL := low_127 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_109769__k11_aux

theorem PEqualNP.Outside.V_meta_109769__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366524774680729631158667617239040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366524774680729631158667617239040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_109769__k11_aux.upper, PEqualNP.Outside.V_meta_109769__k11_aux.lower⟩
