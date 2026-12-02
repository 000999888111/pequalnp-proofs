import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129968__k11_aux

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

def dom_7 : Nat := 0xff
def goal_7 : Nat := 0xb1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1
def roots_7 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

def dom_22 : Nat := 0x550055
def goal_22 : Nat := 0x3f3f33333f3f33333f3f33333f3f33333f3f33333f3f33333f3f33333f3f3333
def roots_22 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_13 : Nat := 0x3333
def goal_13 : Nat := 0xa0f5a0f5a0f5a0f5a0f5a0f5a0f5a0f5a0f5a0f5a0f5a0f5a0f5a0f5a0f5a0f5
def roots_13 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_19 : Nat := 0xf000f
def goal_19 : Nat := 0xdddd1111dddd1111dddd1111dddd1111dddd1111dddd1111dddd1111dddd1111
def roots_19 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]

def dom_26 : Nat := 0x5050505
def goal_26 : Nat := 0xccff0033ccff0033ccff0033ccff0033ccff0033ccff0033ccff0033ccff0033
def roots_26 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xa0b1a0b1a0b1a0b1a0b1a0b1a0b1a0b1a0b1a0b1a0b1a0b1a0b1a0b1a0b1a0b1
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0xbdbdb1b1bdbdb1b1bdbdb1b1bdbdb1b1bdbdb1b1bdbdb1b1bdbdb1b1bdbdb1b1
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xcc3f0033cc3f0033cc3f0033cc3f0033cc3f0033cc3f0033cc3f0033cc3f0033
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xccdd0011ccdd0011ccdd0011ccdd0011ccdd0011ccdd0011ccdd0011ccdd0011
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xecbda0b1ecbda0b1ecbda0b1ecbda0b1ecbda0b1ecbda0b1ecbda0b1ecbda0b1
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xecb9a0b1ecbda0b1ecb9a0b1ecbda0b1ecb9a0b1ecbda0b1ecb9a0b1ecbda0b1
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_7
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (1, 5), (3, 7), (6, 4), (6, 7)]
def r1sG : List Nat := [1, 2, 1, 3, 6, 6]
def r2sG : List Nat := [0, 0, 5, 7, 4, 7]
def mpG : Nat := 0x3f
def pool6G : List Nat := [3311470116864]
def xsM : List Nat := roots_7.map (· &&& dom_7)
def goalM : Nat := goal_7 &&& dom_7
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd4bda944
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0ccaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 8 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30e8d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ca2c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_7 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_7 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_7 goalM u ys) : RunD dom_7 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_7 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_7 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_7 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_7 roots_7 goal_7 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_7 goal_7 := by
    have h0 : isConstB dom_7 goal_7 = false := by decide +kernel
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

end S_7

theorem low_7 : Lower dom_7 roots_7 goal_7 4 := S_7.noCircuit

namespace S_22
def pairsG : List (Nat × Nat) := [(2, 0), (2, 18), (6, 4), (22, 18), (22, 20)]
def r1sG : List Nat := [2, 2, 6, 22, 22]
def r2sG : List Nat := [0, 18, 4, 18, 20]
def mpG : Nat := 0x1f
def pool6G : List Nat := [24284114190336]
def xsM : List Nat := roots_22.map (· &&& dom_22)
def goalM : Nat := goal_22 &&& dom_22
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1ebf1bc1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x154000280028440044
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 23 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x639f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6a8a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 5 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 5 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_22 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_22 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_22 goalM u ys) : RunD dom_22 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_22 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_22 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_22 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_22 roots_22 goal_22 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_22 goal_22 := by
    have h0 : isConstB dom_22 goal_22 = false := by decide +kernel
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

end S_22

theorem low_22 : Lower dom_22 roots_22 goal_22 4 := S_22.noCircuit

def isoMv_13 : List (Nat × Nat) := [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]
theorem low_13 : Lower dom_13 roots_13 goal_13 4 :=
  lower_iso isoMv_13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7

def isoMv_19 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_19 : Lower dom_19 roots_19 goal_19 4 :=
  lower_iso isoMv_19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7

def isoMv_26 : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_26 : Lower dom_26 roots_26 goal_26 4 :=
  lower_iso isoMv_26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7

theorem low_15 : Lower dom_15 roots_15 goal_15 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc, 0, 2)] (by decide +kernel) (by decide +kernel) low_13

namespace S_23
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (1, 5), (2, 18), (3, 7), (3, 19), (6, 4), (6, 7), (17, 16), (17, 19), (17, 21), (22, 18), (22, 20), (22, 23)]
def r1sG : List Nat := [1, 2, 1, 2, 3, 3, 6, 6, 17, 17, 17, 22, 22, 22]
def r2sG : List Nat := [0, 0, 5, 18, 7, 19, 4, 7, 16, 19, 21, 18, 20, 23]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [24284114190336]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 4 => 19
  | 5 => 14
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf88cc21eb3206125a9e61442a7c90e0596ca92ca946a976d82bfc549785844d07638776c74982cc4650d280462ed5aa05885da27377cb1df319304d213e0678d11c09a290a4aee0e05635307
  | 5, 0 => 0xd0b7ba92c2772336be8db99ab98739f5a7c90e05a628c35d9b50d43d947df1398a1670c087f6a35c6874ab8064332150521f5dd5435130c2
  | 6, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f5500550000ffff0033f000f0cc00cccc00c0aa00aa
  | 0, 1 => 0xfee00eefc00f0ff00f0cc0000ff00000000cc330033
  | 0, 2 => 0xfc00fcfa00faff00ccff00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x50c08468c40460c0841ac08450107450cc8460c46412c074189664508c74188094181054100e54188c5420c404188204
  | 4, 0, 1 => 0x20c0841880f41b9604
  | 5, 0, 0 => 0x18a1880aa1b840554c6202814310100a18108060c40450c4042806258100a100e8050c4645486202c54310160a1880a0188054
  | 6, 0, 0 => 0x50c404
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1cff8ca03fff05e3038fae300735
  | 0, 1 => 0xfffffe303fc0e003f0003e8705
  | 0, 2 => 0xe3ebff5ffebf35
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2cad94b035ff6fd352ab8aae26b4
  | 0, 1 => 0xeebcfbf3ffca8a3f280241547
  | 0, 2 => 0xfbf36f4fee3fbc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 20 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 20 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 20 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 20 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 20
  | 5 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfadbc351dfd5357fb98739f5a628c35d947df1398d0f1e738abfb65d8a1670c087f6a35c76e5063676d1e41d76b7fa286784440e5ec464444ba2125c4a4deaba435130c241ed9eeb17eb0134002f8e5c
  | 5, 0 => 0xfe4b2921e75ece4ebf0ce86eb9049c2f9907ccfb89d416e16de027f7155da4021475c3a9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xa850940560
  | 5, 0 => 0x29812
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_19 roots_19 4 s ws hint
  | 1 => checkCutEntry dom_7 roots_7 4 s ws hint
  | 2 => checkCutEntry dom_22 roots_22 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 19 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 19 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 14 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 0 = true)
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_23 goal_23 := by
    have h0 : isConstB dom_23 goal_23 = false := by decide +kernel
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

end S_23

theorem low_23 : Lower dom_23 roots_23 goal_23 7 := S_23.noCircuit

namespace S_30
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (2, 18), (6, 4), (12, 4), (10, 26), (14, 30), (24, 16), (22, 18), (22, 20), (28, 20), (22, 30), (24, 26), (28, 30)]
def r1sG : List Nat := [2, 8, 2, 6, 12, 10, 14, 24, 22, 22, 28, 22, 24, 28]
def r2sG : List Nat := [0, 0, 18, 4, 4, 26, 30, 16, 18, 20, 20, 30, 26, 30]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [15453527212032]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 3 => 1
  | 4 => 43
  | 5 => 18
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6572c06e
  | 4, 0 => 0xfdaaaf94e9564709de11ff24de0b2f19d3935756d30231c3c84f0f71c533b860c4e6c204b8ae3f5eb7b23608b0dbf67aabaf0da0aa01aa0ca9ca1215a1ef4655943eba597eb331aa63a7ba1b601c86625c190c1e598edaa058637236536ae5e94ae2454e400a2fe03f3835163861949b36ae4fe335ff8ae9351f559b322ed3843203a91a315d9a8e24531d1e1ffbce121cd96c191b9aaadb1903966416d5ecb410d4475c0ae0a10a03f3aa1e
  | 5, 0 => 0xecbe9476e7827bf7e374b20ee17a4c91de11ff24c9b6fb73c84f0f71bc639874bb1a8375ad69f7798908f2205afd4e8e586372364f6588614e4a92bb36e74ff534c5e7fb268f6411
  | 6, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa88000155551112a802a80505050508888000155540002a822a8244444444
  | 0, 1 => 0xaaab55400002a2a000040404040aaaa2222444444468a8a8a8c4404440
  | 0, 2 => 0xa000a01540156aa22aa2111155558080000141400002aa82aa805050505
  | 0, 3 => 0xa8a8a8a955555402aa02aa0555055000a0a000010101010000222250505555
  | 0, 4 => 0x55555050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20403
  | 4, 0, 0 => 0x545103414401441400d3408548a42c5100444500f41400cc414040f408e140414d100408530a42c510a4085240408500841c510041851034
  | 4, 0, 1 => 0x9c140414030f41400d0408501b409114a4085290408501a410058f414401940856004092016414400f408501741520034080316414428f4
  | 4, 0, 2 => 0x8524a41000d64144003409d1404084296415800f408510a415200f41440ca408041644450034
  | 5, 0, 0 => 0x802144014008510040051000d0214400f500214429024451005002445010008501040857c4014254510050051003d021440035002152011e085100500214031060851005
  | 5, 0, 1 => 0x2100590214400a5
  | 6, 0, 0 => 0x851004
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe03fedd3caf582c03f80d3dcb6d
  | 0, 1 => 0x1fff80bc00b48fe4b492ff68b68
  | 0, 2 => 0x14b0dffff4ff2c02f00ffe90a7
  | 0, 3 => 0xbdf7ff2ffebff2420002501b6f7f
  | 0, 4 => 0x3fd8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe593fe4e182e58e593fe4e593964
  | 0, 1 => 0x6fe60fd92840fffc69bbb6f860
  | 0, 2 => 0x61c79fe59069ba102e40f9e11a7
  | 0, 3 => 0xfdf3fe4e183e6046911240002e5b
  | 0, 4 => 0x3ffc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 33 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 33 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 33 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 33 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 20
  | 5 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xecbe9476e17a4c91def16efbcae693c2c8c87686c65ecb5abfdddf3ebd212104bb1a8375ad69f7798c419b906813f28561c2f0b0604cc4004e4a92bb3bc70fa53adbffac3967d85634c5e7fb19065d3c
  | 5, 0 => 0xaeb30c78a757d74d8f106827571d9d084f93a7ba3c68d645360efcfa
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x7b66f
  | 5, 0 => 0x55
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_22 roots_22 4 s ws hint
  | 1 => checkCutEntry dom_26 roots_26 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 43 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 43 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 18 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 18 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_30 goal_30 := by
    have h0 : isConstB dom_30 goal_30 = false := by decide +kernel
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

end S_30

theorem low_30 : Lower dom_30 roots_30 goal_30 7 := S_30.noCircuit

def isoMv_27 : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_27 : Lower dom_27 roots_27 goal_27 5 :=
  lower_iso isoMv_27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

namespace S_31
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (8, 0), (1, 5), (2, 18), (3, 7), (3, 19), (6, 4), (12, 4), (6, 7), (9, 13), (10, 26), (11, 15), (11, 27), (12, 13), (14, 15), (14, 30), (17, 16), (24, 16), (17, 19), (17, 21), (22, 18), (22, 20), (28, 20), (22, 23), (22, 30), (24, 26), (25, 27), (25, 29), (28, 29), (28, 30)]
def r1sG : List Nat := [1, 2, 8, 1, 2, 3, 3, 6, 12, 6, 9, 10, 11, 11, 12, 14, 14, 17, 24, 17, 17, 22, 22, 28, 22, 22, 24, 25, 25, 28, 28]
def r2sG : List Nat := [0, 0, 0, 5, 18, 7, 19, 4, 4, 7, 13, 26, 15, 27, 13, 15, 30, 16, 16, 19, 21, 18, 20, 20, 23, 30, 26, 27, 29, 29, 30]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [12142057095168]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 61
  | 5 => 668
  | 6 => 1301
  | 7 => 386
  | 8 => 24
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf7ba5473f5e824c8f0015cb3e72bb954e6f1c9cfe54a257fe062111edce636e4dba9c79cd696529dd012d592ce48ea6ecb07806ec1d001afbb2cfafabb1077a5bacc06c4b6e9206db1916b37b12dba81af282e1aa830f377a7c9bcffa0b62ef59d7098fc9b92df859b7f46cc9b74a1b1993258109511b8409507132592855c949029a3df8fb0fe2c8cadc9a58adcff9e8ad25a8386905973863a706885eb9d6a815d91ff79fba44e7665aafb630f52b8608bae256081090a520796224ae6114b44a3b18b41313323412f8b1f3ff8fee02f17ce652a175fd628738b301f4a341e19987408163d056b0fc1eab508cfe96408a4f363
  | 5, 0 => 0x1d7fe32c1d75e5f11d72372f1c8bc3a11c471a211b9f71731b1b4dc01a84582b1a3441401a1f8a1f1992a77e17f1b38517c1f7bc1717da86170044ca16c27ce916ac27f01529e23d1522d70d1490f3f613ff38a7133d7e8d130937811299d0b312837399127ab31112798db3126a42861218e4cf118424f911546930110273df0fc7afed0efd0c8b0edf78460eb5c2fa0de4fe240d94be3d0d6b87090d44f9f00bfcb3fa0bab56430b8132510b2dcdcd0a438eda0a39d09f099b47d909951314097fa36e0911bc6c08cb54530873633a068cadb70670fc1e066c91c6065b64320606e77e0603c93402440df0021b06ed00f814f700d092470060e8e9000f134a
  | 5, 1 => 0x331b2d0c32aeb147326c424d3218b95931f738ab31e9092331b60575318951a931803d713083f1fe300329692ffca8232f89d5ef2f4577832df0b5422db9676b2db111d22d4b8df22ca7ac082c3d86972c0a6a0e2bbd94ee2b922f072a9a7ccf2a691e3229a7ce752915ee5428bf11b627d1ccc32781638926e2048b26d75c2926d5b84f2667eace2615eb3b25c51e3b25b44c7425613caf2533428d24c44e8223dfc5bb23da19db2371cc512325bac7231cfa3f22a43c2b22759007222f08de21a0c204218f6d032063eb811fdc9b511fc968b71fa9e08d1f81bfdc1f578faf1ec1ac011eba60ce1e7c3a271e4948421e2f8c281dcf0c2e1db01b7a1da4a94b
  | 5, 2 => 0x4df4f8d74da54def4d8ee9264d7c7e364d2dcd814cd94b214bf6b4a74bceb0314b99a8494b8825844b822e084b6790474b65ebc54b0f95cd49cdb3b84989e1e449127b8b47adbf3646b2eecb46336c0845d9e61d45a0290a454761ae44f11758443b372e441fcbd94405551343e253b843c95e8043979b9b433bcd154326180642f79b5f42a4ecff429038914194ff27412b0e31400e02273fff038b3f17e2d23e0331403d97c6873d783a303b8aae1f3ab00bde3a96dbc63a82c7723a595a873a470b2939dccaf939cb8bf3396158e4392f342f388f553c385697af35e57eaa35aa0d2b3581492b34e89a9934d05a2033ef2d0733e748ce339ff61133630de5
  | 5, 3 => 0x662935d0660f5bc4653125d8648b9f2c63b9811063847034637c14eb62fcc67f6269c122623f7186622f6e36621fa481609b9ce06039fe195fd5b8075fab25c55f5a4d3f5ebaf8c75e4d11c55e407e805dbd949a5d6faefb5d07f5a85c377a1c5aee2a895a9662035a8a80815a399f8459f71c9459e746ca59dd4154597c1a1a5859df625835cd1f580ab8e457fb979657bbf91657af15f8578acd3b576b2377573ddde056f8fd8155cd9b0e55b1ba6154b9f2e55426e329541657be53f6d0f753de144353702d415361981052fb5306527c7b2f5131d99551308236512c75ff5123260450b971e74fc7e1b54f600c824f442bd54f10c9314f0a62464e18b199
  | 5, 4 => 0x7c75f3d67c1eec6a7b84b6357a6cb9a979fa75c779f9447079d6306279a1a972799d947779810cb87977217379330e0d777f1efa76e82965766e1d4076616b9675b733d3759869777569191b74e61fe774c78f077495f5357426b762733eacf872c57f8171abb233716ec6487169d041705f695e6fde28616fb7990e6f4268d16ee2c5ae6ebb94b86e852f476e6c5e886e25a7b66df2ec0e6daa3cd66d8d1ca36d57f0ed6d440b5a6cc430e06c7cea506c26b84a6bdac3276b7a091b6b1994346adbe6b26a75e65a6a5f894069da217b69d57bb069ca727b699c20976974da846933e93468ad0012682c369868037141679b44af6708e3db66fc433566cecdaf
  | 5, 5 => 0x931fa01a930c9c4692f56fed92d31be09299e371925ebc1e91c261e491b7bcc991a99600917cd0289161d164912e87f6907466648f713a2a8f5dc01f8f0ab3f58eb509c68e7f07338e63c5e88e0a67fc8d3645e68d14db958c885bda8bbf01c78bb841108b82d0ea8b58921f8b144b888b0f419c8a0ae4f5899013eb8984e0d7889e633e8821662887f6375c875839088710646e8654c07885ac70b38594e13585851780853f7c028515425e84a0101f83dcc7c9837b9309830c413982c244d9828c7af681bc74f081bb9fae81b3d79c813e501a80b3f35d80a2d5e2809b275d8059e03c7fe4afff7fd28db87fa4738b7e5f90477df200e27dc17eba7d8d03ee
  | 5, 6 => 0xa9fbb421a9c30bc1a95ff72fa89a6af2a84b8994a843525ba812ce48a76e31b3a6fca88da6ecded8a6d3b7ada6601a2fa5d607aea5416393a431c2cda41a7f71a33800b7a1c25fefa01381589facfb239efbf0759ef409cb9e4954719e0303d09d1ad0d29c9c9ecd9c2825479c071d709bb367c89bacb3299b80f4439b3978a79ad949269aad2c239aaac1679a9ad5659a6a558f9a05cb0c99c24f2399522cb29940aa6c99379a4998bdb00198384ce297a94266979575449765405e9749b58697288e7b96e617d095fdbc8d95e4c05495e1c33095bdd3019573dc2e956a2f5f9565ab209511b84095071325949db0579486747d946cf86f942d46d993826a21
  | 5, 7 => 0xbfe12365bfc52da7bfa4d19cbf8576bbbf0dd0c0bee66742bec49f4cbe103466bdbdba87bd4dcc96bcd0cb3fbcb3f237bc3daab0bc18baabbbbbae4dbb627323bb48c512bb288787ba0e9a90b9e1ad26b9b7a759b97394d9b96bc6e2b8e59989b6d9ad53b6cb3df4b6784edcb647c903b63eb4cbb609ee37b52b54e0b47e688bb4720355b3650833b33998dfb3397bebb313cfbab2d4b3c4b2780afdb250e823b2465e9cb1f091eeb1be85e5b14f59bfb071d72fb003f694afe6ce8bafd3ec13af707e67af19f387aeb09810ae84dcc2ae667b6fae34bc04adee537baddbc03fada81c3aad645cdead3ee5fbacfe910aac83f5f0ab66f537aae76e92aa3ec913
  | 5, 8 => 0xda9926e4da783d48da3ca3b2d9c1cfe0d9ad3c02d9a427cad96b4500d940dec4d8e3beb3d8b7cce8d7a11a85d5e4ddf2d53c3910d48d3964d4814d22d452097dd42ba471d37c6ad3d3399f04d320b0c5d258d905d1ef3d1fd1250926d0c02ae5d071554dd06774d5cff9bb5dcfdcfd87cfd6fba7cedcfecbcec54f3cce8c0ac7ce5785a9ce3f4b1ecdbe03d5cd9d082fcd39c9f0ccc9505accb32239cb894894cb2bb11dca0e0e10c9f9e649c9498ff4c92ed746c917c3cdc915f590c8c95632c77bf481c72f79a3c70672d7c56e5da4c56c9648c4b39725c49fc80fc4575225c4001a47c33346e0c3329ee9c1f1a0edc1b691d7c1aa80adc11f534ac07c291c
  | 5, 9 => 0xf5ca5cd7f5b58d1bf59f0c57f576f67ef54919edf48e565af45320bcf3f9467ef3210ab8f2281db6f1ce0099f1027b2ef0bacec3f014cb2aef345db4ee2d3186ee28a100edbf2d90edb1d806ed8a31eeed86a0f4ed6b4c07ed1501b1ecfdbca2ebc47838eb06f364ead18594ea94eca2ea9071f5ea64170eea0d8c2ee9700788e8fefd24e8ec2d14e8d20947e8322220e7ea0e83e6f9f403e6f0c63be61bce54e5841bdae4b02d5ae3f68882e39ffda2e252ab2be2261dd5e1d71f42e1c75054e1570914e0fba236e0ca9e29e0b79443e04e2e9ae02c66a4df77fbbedf5168b0df3f6f0cde9f5844dd8aea58dd735beedc9e51ecdc63acaddb59c1c8db22310a
  | 5, 10 => 0xffff033affaa626fff80cce7fedf6901feadd0fffea5ccc8fe6dc03dfe541f34fe3d3118fdd0e60afb94179afb15035afb0bef22fa78588efa66d50afa6303bbfa4aa87bf9d9fdd3f8dd5c40f840905ff83f5b34f8290d25f7ce3a01f703a004f6c35c55f60f0cd3f609c406f5fe4059
  | 6, 0 => 0xa2eeead0a1c1e9d09f7608009e4ff6309c96b1c09b5858909b26f1e09a0ff5b098824e3097fa36e0943acdb0904989008d9b54008d8139808c2875d0890cd080871e9ba08543588084c3d56082f08e2080ea58f07c4c0a307a77654078da7d0074d60e106cc52af06c9f03806c052ef068af35a063becaa063034fb062a9c1a05d4721005bfe30f05b0df5e05952dcf0588bd3c05346cec0504599f04efebed04987103040cbede035f4dfa031214e202f920e902ed04ea02b954d6029aafff025dc5c702440df0020915cc01eff17a01b7415d01718bbb014e0f8f00f814f700b2a159009ec55d0080bcb5007e9005005ec4230052b9e8002afb3f002a5a39
  | 6, 1 => 0x1a0e1e01196015571951ac1018f67cb618ea7b9c1890669917f89e0017ed04ab1791d09916de33d816ac27f0167f9671167e3227163424e815fd83de15e7d96d15b4877f15b3949415b1772f1594ef70157a04071577f7e31575c38714fd11791469b9c61434b78c13f6e81613f0992913db48e61359a394134998b912f4414112a81bdc1286439112443fab11f700f711f3001b11e7374211b0f68811939de6119299121154e887111ab21910f82fb010e9d43d1064ef0c10313e660f72271c0f528fb00f14f6730f0a69570df4d7b40ddb4a700dd90e4d0d96395a0d7a72cd0c57b3560c36a9750b065d900af6a9760ae759fb0ade97f30addd8b70ac1b009
  | 6, 2 => 0x27187daf267c5f242656cead2550066224d6feba24992f442492e0572460e8412442023a243c5d792436027924298d692404385c23c7602023931658236f827522b77649229547492221f285221a68b1220798a121c0536b219a76de21831cb02180da6d21773b2e215b2480214d8dad20fd10f4204e41f81fe940211fc52a7c1fb73da11f578faf1f33e8d71f33bf081efdf5251ebd8cb71e33f1491e2551cb1e1e9ca41dc1954c1d85073f1d72372f1d6c0d851ced24fd1cb82c3b1cb457561caf6bb31ca642361c9469691c7ca1a11b97d45d1b8933b41b729ea91b2ce8521b298c871b2303831ae38ba41ae126f51ad135db1a8746911a7ccf611a22e0d3
  | 6, 3 => 0x34cfa3e0349fbd053482e162343b4e18341abc9532f3ca5832e9ee3132c439b332bcafdf325ff708324d26f83235091b31faa9a7319386a431931c04313b98a831255c9e311bdd2930e3bb023093e28f308f182f2fa473fc2f9a20792f9634912f85b4322f7e16752f74ce902e9ed1a42e440af22e322e792e2fcfe22e274e6d2e1b102f2df087b62de8fde22de5e0982dc155d02da684f32d4a72622d2a35522c4f21532c2b7ae22ba71cdc2b89aa1f2b2683f52aab74332aab4cad2a41adf529ec7d1d29c3318f29a354c329567bcf293ef0cb291f354b290c5f2e28febe8f28f56f2828c7924328a8ac5c286cb8e7285262062829bb3f27b9bfe12780e5cb
  | 6, 4 => 0x43929476433e5672433bcd154319edeb43023e3642973adb424f7ae74244a0e241d8989441ae5c7340fdbf6140a33cfc4052a0b5401715be3f6e9a933eef0ece3ee601e03eb4bd733e8876823e639cfe3decb9903da0d34f3d97c6873d867f143d5867423cff9bb53cf96d553c94afaa3c8765333c6277c03c15c8033bb449b43b982e013b6583fa3b12b7d23b0cbf523abe83ff3aa316733a70df563a48702b3a459bf139a105bd398c4b01397438ee395e67b7390f001538ce1df3383d09673824e1f737892bca37882dd73767bc5e371ea65236d177ef35f3e15035d631db359c7ee43589aed43571e9f4352f2a30352342d83515855534ef2c1634d8e965
  | 6, 5 => 0x4ee958f44ecf38524eb239ba4e9f69aa4e7adee24e1e10184e18b1994dc0d3ee4da435f84d9f0dca4d9bb4834d7085b74d4d47534d2fc3374d0e9fcf4d08c7c24cf280764ce3515e4c7570c34c71d22d4c06f15e4bd22be64ba8638e4b4887044b26bf0e4af656f14a7254284a4d3a6e4a3a6ce04a00aee549f33c6049d5d70d49afec584975da8b48868f94488542c2485001e447f930a847e7c4b5472e25f7471acbbe470d064d46912e38466d2e50466095fc463ec61245d1715e45bdca2545b7cc834580ef2f456d0ba0456bffb4454fe98a454ed80e45224bff44ce56ea44bd03c344648fab444c9f6a4426b100441f3da1441e8c29440e61db43dfabe2
  | 6, 6 => 0x5d5fd87d5d41bc025c7473145b7f4aef5b1fc73a5aee2a895ae5dcc15adfb8825ad882045ad507995a8faf3b5a6ef1c65a4974135a2f34b659f6b9fb59e746ca59ce329359bf46c5599be9b25947d657593d05cf59300b65592789f059256c665920724f58f898da58ef21d358c905b058b1525d58af9784588eb700588ca2c758618538584d6a3b578b542e577b86cb5731a6be56bd89a056ad6a6255dd411155b299f7555f6b0d54e287715467790d544d4f7b540c9c5653f9558e53e695b853de144353cf60ba538d037853478b6e52f1c21552b9fb64520444a351c0976d513f379851183f9450a60a2b5060caec4ff57acd4fabd24a4f1123514f0a6246
  | 6, 7 => 0x684ed56c6839e92c681dcdf968112fc667b21269679d2b4c67640716673cae4a66f5d4c366dc5ccc66d4d2f8669ec374667f883f66238f87660f5bc46606478c6601b23b65b1089e65893dfc656c93bf653ad0616525e0c6646e5826645d4c31645b37f863fc720b6377ed066370f27d634f6d18633877d862d40d9262c0056862b6f130626c702a623f718661cc5aa061c3901461b83cda61b03f6d61534b90612db62360e3049660439dfb603fd9005ff03dda5fecd8325fd200bc5fb564e35fb4c41f5fb36a7f5faa945b5fa419185f69bd775f5480e85f25078f5f1d26105ef01b2a5ec37a3c5ebaf8c75ea605df5e631b1c5dd20a655dab0ef05d8a2b5c
  | 6, 8 => 0x7525a761749eb939749441e2742f38d773ff2b1d73eb4b3a736c0bfb7368a1d6735aedcc727bc017727696507234ab517204dca971fef67a71fe444b71f8c0aa71aac0c971854bc471763d4f70e143927058a8447021ad606f6340dd6f0dd68d6eca9dac6ebf17946ebc63f86ea1dd6d6e708f1a6e5dbf0a6e3765ca6dd999856dccef076db928d66d8d57066d39f33e6d27232e6d1592776d155f576d036e366cdb4d8a6cbf40b06cb199c76c4e77b66ba18ece6b8ffcab6b6e814a6b6555916b4d37b46b36c96b6ae468276a69d27a6a024e2c69ea225669c608fb69bf57f0693aca8969375359692ee9f568f6c7c068d4455768753722686f6762686a7855
  | 6, 9 => 0x80a2d5e2806261b17fbe21717f9d03447f12d6487ef39ffb7ee6153d7ed5a1507ec4255a7e6481407e3a7a987e006d167ddc3a6c7db7f8a17d6d1c657d674b5a7d64ce037d649af07d3c18587cf4a2847cad49567c40495c7c3243d97c0e738a7be04e037bd1b70d7b4556927b29f5077b10d2737af0c72d7abea05e7a56e92b7a40b85479f44c3879ec51b079deb1d779d9cce879d99a8779cd6bc979772173796b6b4b796a729a790fcc1b78df568e78d526dc78188e9d77f7296f77ccec0c77981bf1775e91dc7743d1ef771a614f770aa11376f70c6476f0b141767e156d7627cb177616911f75f6599575611ce67556d4b2754e4cd675382c3875342909
  | 6, 10 => 0x8ec76cc58e7d26af8e4314e28e3f7ac88d24caef8cb4ff0c8cabab228bf12d928b967e3e8b8ae4e98b2dd0538afcbc0c8ae8abff8adcf7268acfdfff8a7c14168a51f6aa8a4e29868a31b18c8a2352358a0cb9c88919d9c188aced4488a1d73687f6375c87e6191d87930d7b87389f578718e5e38709e52e8692217f8681984f8626ce6886202099855da7438547cc89853f7c02852cd6fc85268809851dafd984e9729984a6e100845b88b2843bd4ea831ad7e2831a22438318dd7e8312672082b2d6b1827ee24d827c021681f04f2081bc782981b3d79c8197839381788a918161e53681549f8a814d64868118530b8117467280e9850580d9be2f80c41012
  | 6, 11 => 0x983f8b2b983554a9982ebdb098181aee97b6543a978ad15f975e0ffa974979bd96e9d2bd96d84f3996b4274f96a5ae9c965e8b339639f76395f1e76695f0163b95ea44a595e579eb95e1c33095bfd2c395646979950771c094f034cf94c2b52494b97a6f94a0daa1943f9d9793e6cfad93de5da893cb8d9893b99979939c72a99387205f936ca4019356584093551ddf93481939931939ae931182a492d31be092d1c91592b4184b929678d792808702927b3e35924fe66492439eb5923bd7069227074a91e870ad91e70a7191c3320991c12f2491ba941c91412ba690d388ec908c962d90759de5906ac0ad8fc44b848f885c6b8f83c5848f7434a48ef56faa
  | 6, 12 => 0xa6319f7ca61d7c47a59d6edda58c12f1a57d1fdca4e4dd69a4ce50bca4829f3aa480a4d6a44ef804a4401889a3f23662a3ea6067a3ae418da3368cc4a2f268a3a27861ada2464430a23f864ca20ef659a1ddfb08a1aa24f8a1295e5fa09998919ff28ba39fed01919fa312479fa241f09f9f9e4f9f97b6d89efbf0759ee5935b9ebb2d1f9e1510ae9d8a5d5b9d7cd1db9d59bf379d4921479d470d0e9d3ca2d59d2aedb59c935e289c5047f39c4c4a2b9c35f1129c1bdc9e9bfaa1d09bc5fa859bac9a199b5f2c4d9b5c9c6e9b1062dd9ac599639ac1b3b79ab5ad989a7b68d69a0787bf99a5f2cc999fe7bc995bcc94993f6c979934b36498bd74f098b3bfd5
  | 6, 13 => 0xb2780afdb22dcf2fb1f45d85b1e8acacb0d463cfb0a7c1b5b07d5c4bb066581eb05d3702b04a66f2b041e57db0328fe8b00ac050afd2d83bafcc90eeafaef8bcaf905bfeaf87da89af621250ae8c9247ae667b6fadf59f28adf1bda0adc5e35fad99ae17ad8eaf9ead476770acf28f21acba9654acac269dac8b0ad3abdcb803abdb92a5abb03f0aab6e3380ab66b8e1ab10ef43aad15876aa61bf93aa226dcaaa187b12aa123b3ca9e8f282a9e39ea7a9d456f1a990787ba91a4bfda8fc8faca8fad4d3a8c9fb9ba89d62efa84ee598a81edd24a7d4be6ba7b89cd3a7b758d6a7b112ffa78f0814a6d1576fa6b50909a6857731a6850095a6689ba4a66219f1
  | 6, 14 => 0xbdcd39d9bdb4a4bcbd48885cbd2f62d5bcc463c6bc7eff31bc3ae2e6bbfe3c36bbac4738bb9430afbb841261bb7d8dedbb36063cbb35f235bb02a347baf801f2bac393ecbaafbcbfba3e7326ba240f09ba1b872dba0b219bba08a4b5b9e3b15eb9c3fe32b9b88c03b99ed6dab99d1c01b97394d9b914d863b89fa659b8752a0bb85ae401b8185675b8064da0b7c8edd9b7b3542bb7ab4d34b793f47db77afbd4b7484ef4b7310097b6f38075b6d3e6aab6cc30d1b6bbcb3fb6397581b60a4000b526a223b5213178b4eee7b7b4c96a04b48a7366b4830305b4632db4b43371ebb3d90978b36f17c4b34b1311b32af961b2fbdce1b2e59a62b2b497abb27cdb14
  | 6, 15 => 0xc9b6acf0c982ef46c93a6d6dc9192637c803a936c7fa4dc3c7c08a2bc79a72c0c77c3f2ec76d40f8c757a961c6e9ec34c6aa8fedc6726352c64bf349c6178718c5fd9e63c5cc6c5ac5cbfa1bc5c378a6c5b6bf5cc5a3c767c5876883c57cf72ec561b456c5303db5c5254a33c50f97f7c4f174fec4b76331c3a07f84c36bcc95c3416b38c305114ec232085ac1d7ff42c165133bc162faa4c15dd4f2c10e65f5c10578c8c0ff7e30c0d8313ac0cdf160c057416cc0519836c0513feac0512928c03a5f9cbfe9a4dabfe12365bfcb36acbfb5baf2bf8e2810bf6167a7bf55ea1abef784d3bec1868fbea0830dbe94372fbe24dce1be04fe4bbe00e732bdf5a666
  | 6, 16 => 0xd5e24e13d54e1fabd540e3aad4fed83fd4811c31d43b20a7d3afd9f1d3a7587cd36907f1d34ad45fd33203edd3150e8dd2ccdcd4d25e5f80d23c05dfd2229940d21a887ad1f69b9fd1cf2b62d1b0f7d0d1a7bff6d1304987d0fc7d51d0e43cd8d0aabd8cd0a06ff0d080abebd058c2fdd0580220d02b7e42cff07dd2cfa6f5fecf8cbd3dcee61164ceddbc7cce8c0ac7ce5cfd57ce32d042ce0cd204ce0b1b63cdf71ee9cdc2b693cdb9093acdb1c19fcdabbfaacd39c9f0cd39339bcce3bc31ccdc27e6cc74a398cc6e2252cc6047d2cc4d77c2cbeb4a79cbb133a1cba4ea75cb795abacb3a316acb370373cafddf78ca3d2f00ca1268f2c9f9e649c9ea7394
  | 6, 17 => 0xe2c67b84e27fa5c4e22fdb2ee21f77b0e214b9b9e1fb1143e1e46545e1e22b3fe1d4951de1b42dfbe1a66e70e11d824ae10bf62be0f07663e0c63a42e050a746dfdd9d34df93adeadf6f2322df07d568de9052dade6f5347dd93eb79dd4d2e5add028f00dcfbf807dcf9c580dce55545dcd8aac7dc707dbadc2fd69ddc121738db72e8f3db59c1c8db32cb6bdb2f2337db2bc58adb1c88f3da7a3d0ada58f374da368b8cd9dcb49bd986b4c6d96e14f8d8b7cce8d898c7efd87e4608d83cb9eed8239297d81e865cd80a6b6cd7e00117d7d9ff22d71220f7d70ce76dd6ee3a77d6ba86dbd68e697bd6614fe0d65f3ba7d632a430d61998cdd603fb84d5e955be
  | 6, 18 => 0xeda2a1ffed92bcb1ed3243dded094b89ecdbff0deccc4749eca1f8c2ec73071aec2950bbebd4ade8ebbed021eb9be386eb7d2063eb633606eb5a1574eb523aeceb3db853eaec09c3eaeab69eeadbca4aeab3d615eaae0190ea8616c0e9f422f3e9edf865e99f47b0e99d8a4ce962958be95a1416e951663ae91bc38be9148542e8bf70b9e8824845e87c4650e851f3d1e7e8ce30e7bfa2fae7a1aea2e781e6fce709ec39e6a6de37e6775f4fe5de39dce5a71b7be59dc49ce58743aee5570a1be556e9ace54d7817e5307e86e4c86da3e4c3a4fae497ece1e4704c9ee46cd8a6e464cb04e4407304e42834d1e40a1b75e3f68882e39ffda2e330a9abe2ec858a
  | 6, 19 => 0xfae231f1fad749dbfa2f0ec9f96151e2f93d6d4cf9057406f8dd5c40f8a656a9f88b2cebf843de63f832615ef7e690a8f7c91738f7c77553f763577ef74a156bf6cb0f3bf6b5e703f6ab19b3f6aa5f7bf6298adcf6056820f5ed9449f5e8ac2cf58854ecf52bdc59f517a149f5166acff50f1fd4f5071232f499cb45f4621271f449afd7f4209027f410308bf3fc476af36b039df36a77b0f368c2b2f333b5c6f2c5b2b4f284726df2170da8f1bfc978f158452af155d8dff0fbc433f0cf448df0985d58f097224af087d1edf00baf0eefd3123fefbef4c6ef08b4aaeedc8d8ceea19148ee6e1e36ee177980ee147aadedef7588edde9892edb6f9f3edb53f1a
  | 6, 20 => 0xffed8f1affbd0d8effaafbd8ff95499cff66e384ff52034aff279f43ff0e6f6bfef4b794fe930854fe3503dffde5a2d9fdd9677ffdd0e60afda8be9bfcf3f22cfccb97e9fc9dd9befc76f516fbc0baccfb7e1178
  | 7, 0 => 0x2cde55712c56ab272c5545952c4f21532bf9d69a2b7ff88c2b490f6329bbdef9289999ce27bebc3027b9bfe125bdec56251e67732515df97249ff5e02497746b22fed1a022474c8e21c6893b1fe940211fc3c26e1fc249c41e69702e1e2ba0b81e29e5df1e2551cb1ceeb5ef1c27b8bd1b578f6c1b2ce8521ad5fb6f19d648321986eab11949af151843313c162c98381463a74f1419b80513f52d3d13d00c0b13622b7013195c251288ee2a117fcf9b1070a54c0fb522fd0f7cf7a40f7afd400c6da9dc0b13579c0ae759fb0a9c9a5a09c6edc5090f691808f6698f08211c8607d6cfc00755e2560752e6ef0728aace042f0bce031214e200dfd255001d64ce
  | 7, 1 => 0x55e50f0855604128551e732d53b9c92352b9fb645171b7b9513ae4334f96a2a94f6aa5084f6731104ea7eb694e94281c4dc3a3e64d7085b74cee56dd4c8433894c5a1acd4c17dab44ad7f59e47f6507147e1d63d47dfadaf472e25f7466d415d46261df44543d8694490575344686d624428d30543932059431efabb431deb014207508d41fd8d204188c1e54119170640b192b83fd137863f63e2d23f4a3df73f47ba243e4f75373c94afaa3c148c763ac89b3139a9873238df282537f60e72377f2b0437730f05372727c734b1055a33d80d6533445ff73333773132ab719232a1718931c1c2363161aefe30b117c62eb518e42e71161b2d8b7e212d2c60c4
  | 7, 2 => 0x7ce14cc37cb1f2f17cab4ef27c6dced07a04c1c178a547bc77a09d66776eabe075c4b54d75bc33d87529471774efc037736c0bfb7308fdf9712a8d6570e881db701649ba6f92c96d6f54f8096f4ea54c6e312aad6da1c3b66c18702d6b17bd386ae1d4516a2a8369696d30376964aec26955366066bb133665d903666519ecaa62f7203662c36fa262c15b6962446dd561b03f6d6011f9b36009783e5f9423af5e59933f5e2e0e305dd68d6a5d9269495cc2a3575cba21e25c5b1f095c529d945bd2e1d65b21c40c5a9c45fa5a1b28fc599be9b25945dbf358e6f25c58c2679458af9784584d6a3b57f58c90579c512c57647bd9573d8064564c93565606e488
  | 7, 3 => 0xa25fa3a0a252f922a1cb2f68a18c6593a1454acba0d53b08a096d74e9ff48b659fd341cf9ee863539ea754479e13164a9dbf89be9db708499d7cd1db9d5a4f729d4bf3ff9a2d7b7f992a284c9921a6d7990f53ed98e3564c981c81d197d8addb974979bd965d278f95d2cc1195a5cc9d9515d9ac94580ad793efc792932c0ffa92b4184b925b8bc491c7c61d91863ebb90a071368fe463b18f7434a48f5b40ab8d14c11b8ce78f538c7d293d8bf7695e891acddf887f5fa985d40fba85cb8e45858d3dba8508766b840e858a839f2b3c8215fd6d81788a918140b06480f7dc4880abcf99808c38638072504d7f95d5887f5dffb97f5bec7e7e17e89f7d809bfb
  | 7, 4 => 0xd6950074d36f260fd1e36423d1cf2b62d1b0f7d0d160a645d0acc847d080abebcf966cf8ce7fd506ce6c23d6cd96d6cdcd39c9f0cd3587facb3a316acaea9644ca575ac7ca4ed952c9ea7394c7c55438c5375be9c3e14ac6c13b0927c0049087bf55ea1abeb7bba7bc666fa9bc0693bebaa62ab4ba91efa4ba896e2fb9e3b15eb9ac9224b8a22e58b7eab974b7e418d8b6945b02b61170a5b4ae3198b41bdfa3b331484eb32f8d75b2250ec3b1ed5575b1734439b1391e7cb066581eaf19960baeadce76ae36bc5dae051815adfc96a0ade2fa2fa9e72701a9d456f1a91a4bfda8c42078a7f9f41fa78f0814a6a2b5e6a6850095a4a088c4a468a341a385b72d
  | 7, 5 => 0xfe96cb13fe66fc6bfd9f3052fd6f68affc6db732fc4bc64afb6ff64ffb03fd2ffa9d9133f9777f19f93d6d4cf7c77553f7af5776f7914169f75132b1f65e095df62828bdf609668af5ee16f0f53a7fdff51082ecf414322bf0c4dbcff0bec9aaefbbfc50ef362d54eefb8f7eeea19148ee9983a6ee32119cee22fab7ecfb3426ec4ef7f4ec16e3e1eb6ff03deb523aecea290f74ea15b027ea0d2eb2e9a3dbc4e95dcf15e8df144be8d692d6e884c7c5e7c60b1de781e6fce73aa1c6e67ee6c5e64e4f98e5514195e39fa026e2ec858ae269044ae214b9b9e20eb7c4e201eb39e05b7550dec5635dde666465dc66beb4db2a61e6d96ae784d8d3f1efd8344ba8
  | 7, 6 => 0xffbd0d8efed8b612
  | 8, 0 => 0xea902df2e39fa026e269044ac3e14ac6b98e8086b41bdfa3aacb8ff0a78f0814974979bd92b4184b7f5dffb96f4ea54c62f72036599be9b2564c93562c356191258c480e2583c6991f16380d1e29e5df14e17f6b0d59fc0a09e2bbbd090d6eb4
  | 9, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0fffaaffeef0f0f0f0cccc0000ff00ff00f0f00f0faaaaaaaa33333333
  | 0, 1 => 0xc3c3c3c3aaeeaaee0055005500ff0033ffaaffaacccccccc1f1f5f5fcccc3333
  | 0, 2 => 0x3333ffffffeeffeeeeaaaaaadddd1111bbbbbbbbaabbaabb0000ffffffff0303
  | 0, 3 => 0xffff000000ff00ffff33ff33ccff0033ffffcccce0e0a0a0ff00ffcc55555555
  | 0, 4 => 0xa0f0a0a0ffccffcceeeeaaaacc880000ff00ffeef0a5f0a5fcfcf0f0eaeaaaaa
  | 0, 5 => 0xfcf8f0f0cc99cc993333ccccffaa00553333eeeea0e0a0e0ff22ffeecccc0033
  | 0, 6 => 0xf0e0f0a0ffeeffaaf3f3f3f3cfcfcfcfcccc1111cc0c0000c3c30f0ffcfc0000
  | 0, 7 => 0xeeeef0f0f0f5ffaa3322fefeeeeeffff3333f1f1f1f1f0f0a0a0ff0cff0c
  | 0, 8 => 0xf0e0f0e0f0f1f0f1e0e0e0e01f1f1f1ffcfcfcfc3c3c3c3cf0f0ffff0000f0f0
  | 0, 9 => 0xc0c00000ffffffeeffaeffaeccccffff0000cccccc88cc88ffcc0000aeaeaeae
  | 0, 10 => 0xf0f0e0e0e0e0e0effff11110000fcfc03030303c0c0c0c00000ff0ff0f0f5f5
  | 0, 11 => 0xffff3030f0f0e0e0ababababfffff0f0ff0eff0eeeeeeeeeafafafaf0000fffc
  | 0, 12 => 0x330033ff003300eeee0000aaaaafaf0303ffffeeee2222ffaa0000ffee0000
  | 0, 13 => 0x3030ffff0000333303030f0ff0f000001111ffff515151510000cfcfffff3232
  | 0, 14 => 0xafaeafaeff0c0000fcfccccc0f0f0a0a00f300f30e0e0a0affffffaacc0ccc0c
  | 0, 15 => 0xfcfc30300c0c0c0c2222eeee000000550f0a0f0af100f10030303030ff11ff11
  | 1, 0 => 0xf0fffaabbaa0011ffff0f0e0f0ef0e0a0a000440044a2a2a2a200110011
  | 1, 1 => 0xaaffaaaaf1f1f5f511115555ccccc0c0f0f0f1f1ff0f0000ff00ffff0000ffaa
  | 1, 2 => 0x3f3f3f3faeaeaaaacfcfcccc11111111ffbbffbb0000fefef0f0f0a08c8c8c8c
  | 1, 3 => 0xafafaaaaaaaaeeeefffc0000f3a2f3a2ffffeeee0000ffccfff0fff0f0a0f0a0
  | 1, 4 => 0xf0f5f5f0f0fffff3333000000f0ffffffff0033ffff0f0faafaaafafbaafbaa
  | 1, 5 => 0xffffffcc0f0ff0f0ffcc3300ffff0011fcfca0a0fffcfffcf0c0f0c0f300f300
  | 1, 6 => 0xf0f0fcfc33333030ffffb0b0ffff0050ffaaffff0f0f0f0affff0101ccccffee
  | 1, 7 => 0xccccfcfc332233223333222200050005fffafffaff0cff00fefe00000033ffff
  | 1, 8 => 0xffeefcec0000cfcf0f0f0c0c0000fafaaaaaff0fff0f3300ffccfcecfcec
  | 1, 9 => 0x3030fcfcffff3322cfcf0303ff001100eeeee0e00f0f000033333300fcfcecec
  | 1, 10 => 0xf0f03030ffff0003ffff3330cfcf00000000111100000033ffffff00ff8cff8c
  | 1, 11 => 0xeeeeeeaaffffaaaafcf8fcf80f0c0f0cfefefefefffe0000afaaafaaffeecccc
  | 1, 12 => 0xfffefffeffff0c0cffccff00ccccddddfffff0a0fffcf0f0000f000ffffffcfc
  | 1, 13 => 0xffccffc0cccc888800500050f0f0f000fafafafa000000fffffffefefffffafa
  | 1, 14 => 0xafaf0000a0a0f0f0cccccfcffefefafafefef0f0ff03ff03fffffff0ffffeaea
  | 1, 15 => 0xf3f3f0f0fff00000f030f030bbbbaaaaffffc0c0cccccc0000000303ffccaa88
  | 2, 0 => 0xffffffc0fcfcfcf00000000f00005555fffffffa05050505ff30ff30fffcfff0
  | 2, 1 => 0xeaeaeaeafff0ff000f0f0c0c00000505cccc0c0cffc0ffc0fffff0c0ccc0ccc0
  | 2, 2 => 0xeeeaeeeac0c0f0f0fffaaaaac8c8c8c8ffffe0e0aaaaffffbabababafffaf0f0
  | 2, 3 => 0xfffaffaaffffcc88ffccf0c0ffc8ffc8ccc8ccc8ffccff880000fafa00550000
  | 2, 4 => 0xffeeaaaafcfcf8f8ff00ff0fff00ff55fefeaaaa33303330323232320000fff0
  | 2, 5 => 0x1010101ff00fff0aaaafafa3030f0f000030003f000f0f0f0f3f0f3fffffffc
  | 2, 6 => 0xcccccc88ffeaffeafffcffcc0f0f0f00ff33ff00b0b0b0b0ff0fff00fcfcfccc
  | 2, 7 => 0xfafa0000f0f0c0c0fcfca8a8fffa0000eeeeeaea
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1028021e40e8143801405868141740d82c340440c814301740b0142a044018142813405814081240183c021140800c1e014028101c0d402810020c40582808094018200207403014080140180802004
  | 4, 0, 1 => 0xf80c1e014018081401401814500140f82c340040f8284e0d40f868140d40f80c1e18401808141841302c340440b0144a2440c8042e07411814080140f8881401405884400a40c814081840f83c021e4
  | 4, 0, 2 => 0x5814022d4058bc4a0a414814080140f8145c0140b02c34044058681411401814302d405814080e416014140140c8100207402820021e401814022b40f828540d40f82c1e01405808140141481402174
  | 4, 0, 3 => 0x28042e0c4018045a0740181466014130c8020740301402174018101e01405868080040d028080d40581410014018286201405884340a4018c01e0140181410184
  | 5, 0, 0 => 0x1d82c0a010028ec020003879416410500480a1b02810301e502828021e1fa80c60010001d43e0b1f02802a3b1e81414015018f00a0400a8ec0a0a0083543e031d02802a031c804001150f8e0140103a82c6e0a0200546c050509002a1f018d468015
  | 5, 0, 1 => 0x5814400a02282c0a2502001416052600496a05050602e1e50b014940108a92406390500543e38051200ea1f0190c1e0150191c140108a87c06460500540a25050101aa03218c08a01501914080100280c14012204543e3d0280400a1f0190c02425
  | 5, 0, 2 => 0x2a80c0a0a00a8e41404008794060505060a8a0318148025350f90ca4180f280c08180001d4060505004a2a1f019400200501814300025a80c420a27861406211002802a0b23828021150f82c8c0a00a93806050200542c032381002a1f2681414015
  | 5, 0, 3 => 0x2e00c040a00a87c9a050512140604008000ea000f82c340a40f96c14012b287c161a0501143603028602ea052d0042e1e50f814145906a80c82390500546005050603ca4e05814080150b02c8e0400a80c0a0a0096143e0305004aea1f05004ac1e5
  | 5, 0, 4 => 0xf82c0a0a32286c063902005414040081c1aa03050040e63501978b40400a81414010692d406053102802a030282802545059840a250529800645050054be03008000ea03109689e01501978140400a87c46050500543e0b0296400a1f05814145d5
  | 5, 0, 5 => 0x1814380133a8ec0a0a00831420030280400a0b028280254501814140134a8c00a5a008794d0030280400a5c058144a0a505810020003a87c0a4a0099d476660286000a0b02804004b505884144f00a898061a020054063a3282802a032191408015
  | 5, 0, 6 => 0xf898e00103a80c14013781d40a0400878dca1f0186802005018289e0136a86c16050085d4060429004a6a1f2d828020751d80c8a0100287c0a01000314aa030281002a5c019b030005018e414010ba80c8a0a009ad416051282848a1f01814d4005
  | 5, 0, 7 => 0x1c1d8140103a80c60390500540675020040ea6522828021e50f82c0a0a242980060a0081d406050e02802a1f051200e1e50f82802740f287c1401039cd42c05020041aa032d010b20750182808013928180a0a0092d4e261050040ea010001c3c115
  | 5, 0, 8 => 0x3014140108a87c060f2900544605050047ea5c059b0020053081414013e287c7201000794c00b050040ea5c36028020d50f82c14593da87c747a05005416250d02808a0b05010b20750f8d402790f29e006050200543e0302828eea3b0186000075
  | 5, 0, 9 => 0x1930020725a87c060a00a11406050085ccea1f01978020052480d060a00a81414010612d40a040083504a0b02828b21152a80c8a0a00a8ec06010001d43e05408003ca1f029280280501828026b03a80cfe050500540634009f822a03028042e7d5
  | 5, 0, 10 => 0xf82c140142280c720a460054b8031c80400a1f01a2c140154500c020003aa240a0a00a214ca0a0081c3ca6c050043c8750f864140103a80c0a1c020054760b008000ea1f01808140150f804000706a8ed0c050080140605050602ea0b0282802855
  | 5, 0, 11 => 0xf80cb49003a80c340a008454060a0081ca2a0302810023f50d81002070f287c7034009f943e0b028291ea1f01a38140150f82c0a0a07287c9a0a0081d44c030287002a0302968027d5000640a010ba0141401060454060505004faa1f05814148d5
  | 5, 0, 12 => 0x581414010ba8280217038795260b0281002a032194802545018e8140400a954060a0081d4700a020040ea1630014940150580c340a0228ec0a0a0c079406050500524a0348828080153000c8e0a00a80c8a0100045406052d0042ea031801414185
  | 5, 0, 13 => 0x1808d80a00a87c16590001d406180001c22a1f26828900750f80c14482b280d2a040081d42c610281002a4318148021e501804000725a80c0a040c1b9416910501002a600591c140150f828b20706a81408014a0794063a2d01002a1f018d48a015
  | 5, 0, 14 => 0xf80c029729a82c6005050054600a0081c3ca1f018d4307950281026010f287c060a4b01d44c03028602ea0302810027d51d81414010f287c06450094d492032282802a0302810306751c828021e08a80c60052d0054060a0081ca8a0502004000d5
  | 5, 0, 15 => 0x4d80cbc0400a87c060a2401d414010383422a1902828029a52d11408010f2924060a0c01d44c031c81002a032f028021150191414011fa80c020003845532980501002a4505010021e50800c020003a80c1401039a5436030085c0ea160281048015
  | 5, 1, 0 => 0x5814080133a87ca00a0087940a0a0c07896a0302a78021751d80c720a00a87406050206143e0500800e6a0b02868140454e80c0a0a0c282c02000384547666008000ea1f4e014020050581408013729c4c20500801406432280422a03028042e945
  | 5, 1, 1 => 0xf82c6a013ca84006520094d436032281002a4302148021e50f80c147703a9800a0a0083544c0b028042ea1f05814149f51d81408010f28003205020050000b0d0280881f058289007501884340a00a80c740400a514066505004aca0a020600e1e5
  | 5, 1, 2 => 0xfa44140106a80c1401038fd544032082802a1f02829420d50191414010ba87c70010001d4920b050040ea1b058144a0450f80d220100280c600500a514c00b0280400a1d028100267501948025308a87d400500801406050506134a033602830875
  | 5, 1, 3 => 0x1868080100280c0a0400a014760500a943ca0b0e814080150182802075228ec7a050080153a0b0282802a3b02804000d505828b20708a82c0a250505d4066c050050ea1f05a44020050d80c081803a968080103879546030282830a032d11402175
  | 5, 1, 4 => 0x5814080140280c86302906143e030503c02a1b0181002075018c0b44500a87d50050c001546030282802a5c36028301e50581414014d282cd80a00a1d4060a020054ea0318114140150299402000f28400a0a008794060a0c05c0ea03050054c875
  | 5, 1, 5 => 0x18c0141803a86c16040081d4060a0085c0ea5c0182802ae55182c0a0a00aab406050080143e0b128280ea1f4ca60020050f91402000f28ec060505061558030282802a03558e4140155500d520400a80c720a0092d43e26250040ea9b02810021e5
  | 5, 1, 6 => 0x13015300400a87c3000038794160a0085c0eab30282802885018e4140143a87c060a00ac940a010b8003ca76018280207501814089e00aab0160505005562030282802a490191c1401501815600108aabc0605020614065a0085c0ea1902828304b5
  | 5, 1, 7 => 0x1814c401002a8c0605020054060500800a8a03180280207501adc140120282c86302900543e030283c02a0302808140154d80c720400a82c0ab0008454001f018048483b0181402b655a80c0a0100280c0a180b92d56805050041aa03109b014185
  | 5, 1, 8 => 0x191cca0a00a970cc05008014700a0081c22a1f0183c025351d82c0a0a00a80c0a0a0c2e14760a0081c3ca9b01814021750199414012228003e030780500003010280280b17828080150c814141808a80c605a0081d406910500422a1f0582802b25
  | 5, 1, 9 => 0x1884d85a00aabc160502005576980501002a0b48828021150181498011fa8ec0a010003141605050111aa030280400695058c0140103a87d740a0081d406430214830a035c914140151d80c0a040c285806050085d46005008003ca031d02802115
  | 5, 1, 10 => 0xf80c020053a89806010b81d416050085c96a0b109b0140150f80ca00a00a80c08010399d40a010003422a1605814021750196808012b292406050c00143e93028057ca0347028080150181002073728ec060500af54060a02004aca1f4c02802bc5
  | 5, 1, 11 => 0x190d520400a9240a0a00835416430214802a0336028026d51d82c0a0400a84006050506143e0b0527c0ea0360014080154ca60140108a91414010f04543e520094c3ca0b0282802b851d80c0a1852a87c0c050500540a040c0003ca0302afc024b5
  | 5, 1, 12 => 0x2f81402000f282802070f12d40605008007ea1d01810020750281002000f280cfe050080153a03050040ea0b600140801501828089603a8998405020054920b0280400a03108e4140150f80d020003a80d720a0081d406050500582a035581414015
  | 5, 1, 13 => 0x182802074d287c2c4a0081d486520087822a1f01814146a50f9980a1800288c0a0a00845420030282802a03050100209501885860a00a87c0634241f94060a190040ea0302810304b51300c8a0400a80c8a0400a51414180387822a3b3301414185
  | 5, 1, 14 => 0xf8144a0a06aa8c060a0081d40605050058ea0b63014140152f80c6a013ca85806050200544c03020600ea1005814140150181430170028ec0645050054760b028054aa0305010900750182808013a287c0a0a0083144c0b0289408a036282802c45
  | 5, 1, 15 => 0xb02c0a0400a8ec060a0c01d544030080194a0302850140150b015300400a87c06010015943e0b0289400a1f5da60020050d814080106a80c720400801476030280592a03640e4080150f8e00a0a0c287c0a0a4783543e05050381aa0001814022d4
  | 5, 2, 0 => 0x5814021700280c8e0a020054065a0200488a1f5400400075018280801222898060500b054060a00a9c22a3b02860001e502828021706a87c3a0500af94060400a500ea0b02810024b5018c00a1800280cd8cb05005406052d05002a0b0282802c75
  | 5, 2, 1 => 0x1814140167a86414010392d43e3a050043ca0b23828080150f80c020003a80c08130081d59c030280400a1f058141412501814081200a89816040081d47603050040ea1f21948020d5018159a0a00a8580a04250054aacc0282802a032396808015
  | 5, 2, 2 => 0x18042e0725a9c4c2910500543e860280400ace0581402005058c00a0100280c0a140200543e0329060a6a1f0b11c9401501914140125a8ec160a0081d476860282802a0b02810028250f80c14592b28c00a0a0083555e03020040ea3b02804001e5
  | 5, 2, 3 => 0x1814080169280c140103ae1406652280400a5f01814300050f80c900003a87c0601001d14060a0c01c96a19050040e1150181428014a280c0a040c00140602050050ea0b12828080750000c0a0800a344c20a0081d43ed0050040ea1a05010021e5
  | 5, 2, 4 => 0x2480c020003a89806470200542c032281002a1b018680801501828025608a82c0a2505045576980500422a1f018280272501b50020003aa6c064502005406432906022a3b018e40200501814080169a8ec06040081d43e0329004a6a030282830635
  | 5, 2, 5 => 0x2860001e08a81002000387943e030080088a05008003c4b513308080103a80c340a0085d406052d004c6a100190ca40150b02c0a2502287c16250d0294be030280400a03050040e4b501b200a0400a9540a0a00879416050a82808a1f0594802535
  | 5, 2, 6 => 0x1978ca0a00a87c060a3501d406750281030a0302804009a50f91c140106a80cca010001d4066c008010ea10018280207505814140131ab5406050080140a0a00878a8a1f0191c020051d80c02a503a97c1605008014160a0081c96aba0501002075
  | 5, 2, 7 => 0x181408134a280c6804009f943e0b053640ea0302968085956c02c0a0400a8eccc0a0081d44c8a050040ea1601810020752e00dae0100280c86652280553603020040ea1f0591c020056b00c0a0a00a87cb60505005406500501002a0b2194802115
  | 5, 2, 8 => 0x1828027408a80db6450200542c0b020040ea031b828080150581414042ca954063a05005476030286000a3630814140156d02c0a0a00a80c820a0c10143e66008000ea1f02828901e50f8e0141803a86c065e02005406040081c96a1f0282802735
  | 5, 2, 9 => 0xf80c7c0a00a8980a040083543e190282830a000182802ae4058840a2505287d840a00b714b86c008003ca0b3a8140801501814981825a980160505005406010b8000ea03051200e115
  | 6, 0, 0 => 0xc820a009014001f018e8140155982c0a0a008458b803360280287601814b44c008459a20b02828080161300c8605020058001f1c028020750f80c86050c0019c00302828080160f80c0adf050059bc1f01828027460f80dba05050058160505010480160f9688a0a008798000302828026b5
  | 6, 0, 1 => 0x7187c16050500583e0300800f20760f80c1448039f98001f05a441401501814340a0200583ee201814140160f82c0a0a00b858aa03029681401601b6c0a0a0084583e0b02828026e60f80c0a340094d8003b01814020050f814a4010007980a2505010021e60f82c0a0a0085d9361f0197814016
  | 6, 0, 2 => 0xc0a4c0092d43ee501814141860f80c740a00a5183e0302b90140162e01414010f0459bc0302829180161d80c8605050059bc1f018e4020060f82c0a0a0099d83e0b6e814140162e37806050080183e0302afc1401605814980a0084583e1d01814141865500c0a0a0084583e0b050040eca6
  | 6, 0, 3 => 0x18141418000458060a02004000760fb9c0605050058060505010a41861d87c0a0a008798001f0c814140157307c060a0081d83e03028293e0161d8980605008018003b05814020050007c0a010003543e36018141401601adc0a0a0092d800030d028080150f80c60052d00583e030512002076
  | 6, 0, 4 => 0xd80c0a250200583e031a814141860181414010684583e03050040eea60f8740a0a0099d83e4302828020d60f82c60050500583e030282802b667487c0605050058062105010020760190c600a0081d8361f01914140160f80c8605008019d00302828080160f90c1452008798000532828021e5
  | 6, 0, 5 => 0x6c0a04008794160302804001160f814140106bb58001f4ca60140150f80c0a0a460618001f22828021e54c80c0a01000458b82601814080160f80c140103b7183e0b21814020060f80c0200038458b81f01814300060f80c0aec0080183ee705814140161d80dd6050080183e360581414016
  | 6, 0, 6 => 0xf80c0a0a0c14d806052d010a401601828b201038458060512828021760f80cca450500581605050041a1160fbbc0605050058920302828026760f8980605770059a21f01814300060fa240605050618361f018283007601adc0a0a0084583e5a050040e1e60f80c0a040099d8760302b5c14016
  | 6, 0, 7 => 0x6f01414010f04580621028289e0167112406050500583ee505814140160001414010b87943e0302828028060f80c0a0a00af58b83b01814140160f81414180387983e0b0e814140160015406050500543e030280400be6018840a0a0084583e0302b5c0200601814b401000459e01f0181414016
  | 6, 0, 8 => 0xc420a2780543ef201814140160f924060a0081d8be0302804007960f82cc205008019e21f0181414186018140801001e58b81f0181402006688ec0605050058060554828080160f80c6a052d0058001f050600e1e5058141401000458160505010a40160f80da80a0081d806050200400076
  | 6, 0, 9 => 0xf82c6a05050058000302828025452f87c0605050059361f02828021e60f82c0a0a00a0183e0379814140160007c8652008794361f01828020762e07c0a0a0083583e0302969180160000c0a18000454000302004000750f80c6a0a0094d83e0b0280400be60000c0a010012d4aa030282802946
  | 6, 0, 10 => 0xd87c0a010007983e0b02829180160f80c0a0a0c2958064302828301160190c14040081d83e0312828020762e07c16050080183e0302968025360f814d801000798920302968140166887c0a0a008358064302828024b65100c14010384583eaa01aa4140160f80c0a0a0094d806f40282808016
  | 6, 0, 11 => 0xf80c14f70081d95e1f01814141860f82c0a0a0094d8001b01814021756887c16050080183e0b44814140160d87c160a0081d80a0a290043c1160181414017b04583e05050603c1160f80c0af50500583e0a020040e1e67007c0605008018003002828021e56f09806050200583e05050043c4b6
  | 6, 0, 12 => 0x6f0ec06050500583ef801814140160d80c0a0a02061806052d028023f64c80c0a650500583e032082802076029681404008798004901814141856f00c720a0084583e0302828029a60f80cca0a0081d8060536028081860f80cd80a00a1d83e03028293c0160000c0a01000454060a0081c224b6
  | 6, 0, 13 => 0x4d87c06390500583e030296802a560190c0a5a0084584c0302810a40160f8980605020618003b33014020050f80c0a520c00183e05050043c8760190c0a0a008459e21f05814140160f80c0a0a00be58001f01814144850f8980a980500580005050041a1150800c860505005876030500400076
  | 6, 0, 14 => 0xda640605020058000302b50140157d87c060a0081d8000505010301e50d87c06040081d8b803029b0020060007c060a00a9d43e03053e8020760f82c0605128299461f0181414016131240605050618060505010024067407c06050080182c6001814140161300c0a01000458000b0280400115
  | 6, 0, 15 => 0x6880c0a0a0092d82c6005814140160f80c820a00a1d8060536168080161d87c0605050618005c019b0020050f80c0afd0080183e0b0282802a560590c0a0a008458b80302828301162e00c14040081d83eeb050040e1e60d82c06050200583e0302bf0020062e00c0a0a0092d8060a0081c22876
  | 6, 1, 0 => 0xf80c1401039b98b803219b0140160f80c0a0400a519320302828021765787c16050500583e03050042e0760f8980605460058060505010028d66880c0a0a0c0459a20305010020760d80c0a5a0200583e0321828a41860f80c14ee0081d83efe01814141861300c0aa902005806eb0280400116
  | 6, 1, 1 => 0x1d80c0a01001e583e03050040e6760000c0a0a008fd43edb02828021e68000c0a0a020058064c050040e1160f8141452008358760302804000760d82c0a0a020058004905814140150f80cb40a009599bc1f01940140160fa64060a0c01d8160536028080160f80dfe0500801816030282802176
  | 6, 1, 2 => 0x2828021e089018e21f01828020760f80c0aa90080183e2605814080160f82c0a5200801a061f0181414016000ec06010001d43e0b0190ca40160f80c720a008458166102828021160006c0605020614b803028280211601814140400c09800052d010021e50fc04060500801806052d02802176
  | 6, 1, 3 => 0x6f00c0a0a0092d83e0302828030560000c0a0a0c05d4160318014140162e02c0a0a008459361f01815dc0160181414040c05d9320318014140160f80c140103c1183e0318028020760f80c865a2900583e0505060001e62480dd6050500584c49058141401601814680a02005806f30299414016
  | 6, 1, 4 => 0xfbf816050500583e0322828080160f80c86010001d9c003028280211601814ca0a00a518062102810020063887c160a0081d95e4901814140161d87c16050500583e0383014140166f00c14040081d83e030527c020760d81414010f0458064318014020068187c16050500583e036001414016
  | 6, 1, 5 => 0xc720a020054060a020040e7e60007c4c05250054001f0190ca41858387c06050500583e030282802566758141404008798001b01814080150f80cb4450200583e030280400ea6018c00a5a0500583e0321aa41401601814720a020059a20b02828021160f82c860a2900584c030299414016
  | 6, 1, 6 => 0xf8840a0a0087983e2601914140160f80c8a0a00a5183e052d004001e600288060a00b2943e03029b03000601b0c0a0a020058001f01828025650007c16051282943e1d01828020760007d76980500543e0b60014140160f82c0a250501183e9905828020760f80c0a0a009f183e266101414016
  | 6, 1, 7 => 0x1828020003845806050501002e160181414520c0458060a02148020760f80c14040c01d806052d010021760000c60050506143e0302828304b60d89806050200583e0305128020760006c1605020054000302828021756f00c0a0a00a1d83e030282a101860fb94060a0081d8361f0181430006
  | 6, 1, 8 => 0x2c0a0a0085d43e031a828020760f80c86520094da121f01814140160581414040085d8001f0190ca40150f80c0a0100101936de01814080161300c0a250200580605050100267670170066c0500583e0b02828027c601828080103b299d00302828021164c80c0a0a02061800030296802175
  | 6, 1, 9 => 0xf8d40a010007980003180141401501814140400c1183e0302828308760f80c0a0a00c3183e030542c020760f80c148c0081d83e2601828300762e07c06010001d83f0a018141418601968ca45050058e20302828080160d80dd6050200583e0b05128020760007c0a180007944c030282802176
  | 6, 1, 10 => 0x2e378066c0500583e031c828020060007c060a0081d406054c028080161b00c0a0a0200583e260190ca40160007c16432900543e03640e414016018c00a0a0094d83e0536028020d66887c06010001d95e1b01814080160fa24060a0081d83e0305010020760f90c0a0a0c0799ca030282808186
  | 6, 1, 11 => 0x4ea6406050500583e0502004001e60f82c0a6c0080183e1602a60140160190c0a04008018003b02828021e574170066c050059320302968080160f80c0a25008018e20b028280801601bac0a0a0085d83e03050040e5360f80cb4040081d8361f02828020d60f80c140103c358000318014b4015
  | 6, 1, 12 => 0xfc380605008019320b02828080161b02c0a0a0200583e0305005280766f07c720a0087981605051480211601ae40a5a0500583e0b05010020760181402000384584c0318014140160002c6005050054b8de02828021e60f82c0a0a0092d83e0b0282a100160d87c160500801806430282802636
  | 6, 1, 13 => 0xf80c0a0a009d19460302828026760000c02000384543f1001814140160f82c0647050058060587828080160f80c0a0a00a1d8201f01814140160000c0a04009b943e0302930141867887c060a0081d8060500800f211601815520a0084583e0302804010260f9d40a0a00879816054c02808016
  | 6, 1, 14 => 0xfc2816050500583e0302c44020060f8580a0a250058063075814140160f80c8e5a0500583e031a814027960000c0a040099d43e4302968021e67280c0a5a020058b81f019b0141860f80cb40a0091183e93058140200601814ca45050058060505004225460f80c0a340080183e030282890076
  | 6, 1, 15 => 0xf85806050200583f1005814140160f82c0a0a00a1d8065a32828020766f07c06010001d83e0302828240160182a2401038458002601814021750faa806050506183e03050054a0760190c1401038458000332914140150f898160a0081d9361f01814080160007c060a2401d4001f0182802745
  | 6, 2, 0 => 0xfbac0a010007995e1f01828020761300c0a040099d8920302828020760b124060505005a261f01814140160f80c0a39008018160505010940160f80c14130081d8060505060224067282c0a0a0200583e0a0081c3c1162e07c0a0a0c0798001f018d4027956f07c065e050058060505004804b6
  | 6, 2, 1 => 0xf8142601000798004901828020752e378063905005806053602830116019b014040081d9bc0310814140160007c06390080143eb305814140160f80c0200039f983e0505450021e60f80c0a5a2600583e0b02828028260000da80a0081d44c0302828081860f8140200528798b8030281002006
  | 6, 2, 2 => 0xf80c86390500583e0b02930140162e00c0a0a89005800035c814140150017c060505005406050501002536018158a0a0200583e03618140200601814140108a2183e9901884140160f8581605020059a20302810020060d80c0a0a0c0458360305010020760fc5406050500580a5a050043c116
  | 6, 2, 3 => 0x18141516008458b81f059b0140160001414010f12d44c49018280207600074060502005536030299414016018141401089018009d01814140150f80c020003b2983e2601810020760fa6406050c00183e030280400e160f80ca4010001d80a0a020040e1e60007c060540801406250501002076
  | 6, 2, 4 => 0xfaa816050500584c0302968080160f80c4205050618b803050040e1160f80c0a0a00b498001f0191c1401501814b40400a5180605328280207601814d80a00a1d82c0302994140167880c0a0a0200580005050603c11501814140400a518000a020040e1e505814140108a218001f0182802445
  | 6, 2, 5 => 0x1d82c0605050058063405010020760000c0a0a00a6953a2601814140160f87406050c0018160505004224060000cca0a0081d4000336028028751da640605050058064102828301160f80c0a0a00b4d8001f0b014940151d87c060a0081d8320302828024b66100c0a0a020058e21f0181402006
  | 6, 2, 6 => 0x6f00c0a04008018001f0591c140150f85806450500583e0302c5c140160f80c0a98008018060512828021161302c0a0a0200583ebb01828020767007c0a0a008799361b01814080161d80c8605008018b86101814140164d87c06450500583e0302804010463887c0a0a008359a203050040e116
  | 6, 2, 7 => 0x28c06050500544c0302828029a60580c0a250501183e9902828020d60d82c0a0a008458060505004223f60009806050206143e035b814140160f80d9005050058360302810020763887c160500801806b9758141401605814d80a008458760302968140160f8980647050058761f02804001e6
  | 6, 2, 8 => 0xf80c6a050c00183e03050040e5660faec160a0081d8b81f018e4140160f82c0a0a8d8058001b01810020752e02cc2050500583e0310814140160fc6806050500580605050060411601814140108c6583e030280400b660fa28060a0081d95e0302828080160f82c0a0a00c6183e031286814016
  | 6, 2, 9 => 0xfb940605008019d01f02828021e60f828020003879954490181414016000ec0605050615a21f018e4140160f81414520c07983e0302c3c02006019688a0a0200580605050042e0760f899840a0081d806051a028021160f82c0a98008018320302828021160fa6416050080183e0310814b4016
  | 6, 2, 10 => 0xfc7406050500583e0322828021160f81414013f07983e033a81414186059040a0a008459bc03050040e1160000c0a0400a514064318014a40160000c14010b81d43e0b10814140160f80c0a040c00183e032802803046518980605050058060a020042e0761d80c0ad70080183f1c0181414016
  | 6, 2, 11 => 0x688ec060500801800031c828021150182802073f0459361f01828020760f82c0a4a008019d605050043c1160fc7c06050500580003218c0a40150f80c0a01002f58b83b018140200601814720a00845a3c1f05814140160007d5005008015a21f01a441401600170d80a0087943e0b0e81402006
  | 6, 2, 12 => 0xf80c680a009f983e0302968145960f80c42eb050058361f01804000765d80c0a0a0200583ed805814140168987c06450500583e0302828026d60f80cd8010001d806c302828021160f858060a0081d806db029941401600098160502005406300282802076000ec06050500543e260181430006
  | 6, 2, 13 => 0xf80c0a010014d8060a290040e116018148a0a0200583e0b1a814020060f80c14180384583f1f05814140164c80c0a0a0092d8000318028020752f87c0605008018001f018140200501814140108c818361f01978140160f80c14010392d83e030282802bc60000c0a040980543e030282826946
  | 6, 2, 14 => 0x1d8980605050058060505004ce116000ec16050500543e030286000a560f8140200038799d01f018e41401601814b445020058060a0081d941160f814140400835816030501002076002bc0605020054160302828024b64c80c0a0a0c045932030501002076000640a0a0092d4060505005c2116
  | 6, 2, 15 => 0xcb4450200543e0b02810020065d82c0a0a020058065a05010020760022806050500540643028280254601814b40a0092d83e0321814140160f80db6450500583e1605828020760f81402003c8798000322828080150181414042c80584c0375814080160f80cea052d00580621029b014016
  | 6, 3, 0 => 0xf80ca005050058000b02894140450fb0806050080180a0a02004001e60f82cea05050058062102894140165789806050200583e03050040ec4600344c2050500540003028042e4b56f07c0691050059e21f01814020060000c426c050054e20302828021160f82c0a0a00af18001f008000e1e5
  | 6, 3, 1 => 0x640a0a00845406054c028021166f0ec06050080183e03050040e1160f80c68010001d83e43050040e1e67280c14040081d83e03050040e746108141404008798760375814140160181414040c01d83e0302804012160f80c140103a1d83e2602828020d6218c00a0a00879806055f82802116
  | 6, 3, 2 => 0xf80c7805050058e21f30814140160f80c0a010048983e05008003c116000ec06050200554403028280801601814b4650080183e38050040e7e60000c0a0a00ae14064302804001160190c0a04290058e20b02828021160000c14040c01d43e2605814020060007c0650050054000302828304b5
  | 6, 3, 3 => 0x7007c06050506182c0302828080160f80c980a0081d9360302968080160007c0634009f94361f02828301e60faa8064329005816054c028021164c82c0a0a0084595e1f01814020060b02c0605020059360302828080160f82c14010384583e0536028301e60f80db643290058000321810a4015
  | 6, 3, 4 => 0x181414040c045806db18014140160f80e46050500583e032d1140200601814b4040081d8060505010027961d87c06050c00182c0302968080160f80c8605460058b81f01814140160012406050080143e032282802006018161e0a008458060505010020761300c0a0a00ae183e0b0280400a56
  | 6, 3, 5 => 0x1814400a0200583eaa01828020760000cb4040081d492032181414016018144a040080183e3801814140165500c6005050058b80b019b0140160f80db60a0081d8001f058141459501b1414040081d83e0302b2c140160000c14040081d4360310814080160000c0a0a0092d512030282830116
  | 6, 3, 6 => 0x1300c0a0a0092d8000b02828024b50fc900605050058160505128021160001408010007949c1f01814140160182802070890183e160191c140162e00cd85a050058b81f050040e1e6131240605008018160505010020760f80c0a010032583e6005814140160b02c0a0a0200580605050109e186
  | 6, 3, 7 => 0x400605050054060505278024b6019b01401038458060505010028766f00c0a0a00b2983e0321814029460fc940605050059c01f01814140161300c0a0a0c04584c0305010020760002c14040081d4b8030280400116000ec060500a954062102828021768500c0a0a0200583e030506000076
  | 6, 3, 8 => 0xfaec0605008018005c019b01418501814140129845806052d010021160f80c14010383583e0302828307e62707c16050500583e160591c140160f80e4c05050059a20302804001160800c0a0a0094d83603050040e116218141404008798000302994020050f8144a0a00879984030501002076
  | 6, 3, 9 => 0x1d87c16050080183ebb02828020d60f82c06010001d83e0505006041e60f80c340a02005806052d0109e0160fc9c0605050058064302994140160026c06050200543e99018040007601bac14040081d9c01f05814140160282802070f04583e03029140200601bac0a0a0092d8060a00a980e116
  | 6, 3, 10 => 0x7880c0a0a008458062118014140160f80c8605098058060505005281160002802070f0454001f0191402005000eccc050500543e0305004000760f80c0a590080183e0302828ba01605a240a0a00845816050501002116000580605020054064302968ca0160007c061a0500540a0a00878224b6
  | 6, 3, 11 => 0x1814140108a6983e0302828c80160007ccc05008014060505278021166100c0a0a0084581605050109e0160f80cbc5a0500583e0310828020762e12406050500583ebb05814020060000c0a040092d43e032d004000769407c0605050058760505004001e60f80c0a0a0c32983e0b050040e0d6
  | 6, 3, 12 => 0xf80c865a2280582c26018140801600058160502005406db02828080160f80c0a180001d9bc1f050040e1e60d80c8605020058005c019b0140154c80c420a0200580634050040e1160f80c86450500583e1d01804000760190414010384583e0394814140160d87c06390500583e0302829f8016
  | 6, 3, 13 => 0x2e0141404008798001f01860000756f00c0a01000459f61f02828021e601b6c0a5a0200595403028280801601b6d72050500580003028042e0050f80c0a18001e584c0b02828021162e00c0a25050059c01f018151801601816540a0084583e0302968027e60f82c14010001d84c030281002076
  | 6, 3, 14 => 0x78970066c0500583e0302828032b62e098066c050058005c059b0140155780c0a0a008458064302828021762a87c0605050059549d01814140160181414040c00183e037f814140160f82c0a0a009f99441f01814020060007c720a0087943e0a0081cfc1e60009806040081d4005c0182802a65
  | 6, 3, 15 => 0x19688a0a0084583e1601814020060f80c0a0a0c3a983e05050043c6e60f80c14520094d8760302828027962e00c0a650500583e032182830076018840a0a0206183e031a804000764d87c06050080183ec302828021e61d80c0a0a0081d8001f1c014140150190c60050506183e05053b8021e6
  | 6, 4, 0 => 0xf81414010383583e1602828020d60f80cb40a2c81d83e0302860001160f80c08010001d8000318014020059392406050500583e0b0282802ca601814152d0084583e0302804007960f82802076507980605050042f2c6018141404008359bc1f0182802a76000ec060a0081d43e030280400076
  | 6, 4, 1 => 0xf80de805050058b81f01914140160f80cea0a0081d8003b02804001e50f80e60050500583e0302828025460f80c02000394d83e0302828900160007c065e0500543e0302828032f60580c0a04008018b8de01828020766f1240605050058001f01804000759700c0a0a00845932030281002006
  | 6, 4, 2 => 0x190c60052d0058001f0190c8a0150f80c860a0081d8062102828080160f82c0a01001e5806052d0100200601894340a020058060a0216402076058141404008358be0302828020060190c60050500583e7801814140160f82c0a010001d8001f050040e0d50f8581605008018b81b0181408016
  | 6, 4, 3 => 0xfb0806010001d83e0302804008766f01414040087983e031c829dc0160fcc4060a0081d8b80302829dc0160f89806010001d8001f05804000750f80c865a0081d8062102968080160fc280605008018005c018e4140150f81414010f41183e03054480207600228060a0081d5a21f0191414016
  | 6, 4, 4 => 0x18148a0a008458162102828080160f80c0a520094d8b81f01828300760f92406050506183e03050040f3460f80c0a0a00b718164318014140160007c064300a5d5760302828021160f90c0a01000799ca0302810020060fccc06050080183e0302cc802006058141404008018b8030282802176
  | 6, 4, 5 => 0xc8a0a008454001f01948025352e07c064329005954260181408016018141459008459a21f01828300760f80c02005281d83e0375804000766f00c82050500583e0b0282802ea60f81414010684581603050040e1160000c0a040c00153203050040e1167006c06050200583e0b2182802076
  | 6, 4, 6 => 0x282802000f04580a0a02148021e60f81414040c0798920302aa4140163887c0639050059a21f0190ca40160f80c0a0a894118064302828081860f82c0a01000459760b02828021160f8161e0a008798065a050040e1160f80c26010001d83e05050041a8265100c14040081d83e610182802076
  | 6, 4, 7 => 0x181414180892d83e0b30828020763002c0605050058062175828080162e07c060a0081d9f6de01814140160f80c1401039ed83f0e018141418601c8c60050500583e031c828030460db7806050200580605050600e116018141404009b58b80302828030462e00c60050500580605050040e4b6
  | 6, 4, 8 => 0xc0a0a0098d43f3501814140165100c0a0a00a1d83eaa01814020060f8d40a0a008798001f05828b20750190c0a520084580003050600e1150f80c8205050618e21f01a44140166f00c720a020059c01f0190ca40160017c06050080140003050040e4b50f80db60500801800030281002005
  | 6, 4, 9 => 0x4d80c0a0a008458b81f05828020760f92416050500583e0b050040e7b66f00c0a0a0085d8000321948021150f814148c00879806430282808016018140200089018b81f02804001e65100c0a0a008458000505010020d53000c0a5a0500583e0302828028d61d80c0a0a0c00183e380182802076
  | 6, 4, 10 => 0xf814b404008799c01f01828020760b00c0a0a0084583e0302829f418601828080103b118e21f05a44140160fc0006050500583e0b01a44140160f80c0a0a008fd8361f050040e1e67000c60050500584c0302810020060002c0a040080143f3601814140160190c0a5a02005806b92181414016
  | 6, 4, 11 => 0xf80c0a01000358b80302828081866f07c06432900587699018140200601814140400cb183e0b0282a6e0160181414013c8458761f01804000767d87c0605050618361f01814081866887c160a0081d93a0321814140161300c42050200583e0505004a61e66f00c140103b2980605050040e116
  | 6, 4, 12 => 0xf81414014a0798060a0213c020760f80c745a05005806eb02810020060fa4c16050500583f3605814140160f80c1418039f983e0305005200760000c140103845406052d028026b60f80c0b380500583e1901814140160590c0a0a020058760b01814020064480c1401038458060a020040e116
  | 6, 4, 13 => 0xf80cb2010001d83e034a828020760f82c0a010003583e163081414016001c4c2050500543e0302828306e60581414010892d80005008003c1156f00c60050500583f0e05814140160f80c0a0a0c05d81605050040e1160b02c0a0a008458760302968020060f814140106c619a2030282808186
  | 6, 4, 14 => 0xfce41605050058060505004228760f80c0a0a0c19d83e0302969f40161d82c0a0a0080183e0300a5c000760f8141401000358060526028301160f80c141803b299d01f01828020761300c14010384583e0310814020060002c14010384543e0b20814140168500c0a0a0084583e030282830e16
  | 6, 4, 15 => 0x5107c060a00b2983e032d0040e7e60f8141413008798b80302968080160f80c1401039f980a5a32828021e6000ec06050c0015bc1f02804001e60f80c720a0200583e03051c002076059840a0a02005800033a814080152181414010f0458b80302828080160018006050500558403050040e116
  | 6, 5, 0 => 0xd8141404008798001f01a4414015019040a0a0090183e031d014140160f80e7405050058b80b02828080160f80c0a5a0085d8c02601814140160018016050500543e3802828020760f80c6005050619f61f05814140166880c0a5a020058361f058140801601bac14010384583e0b02829f4016
  | 6, 5, 1 => 0x3e26018e4140160f80c140103b2983e0b050040e7e65107c06010001d9c61f0181414016
  | 7, 0, 0 => 0xf80c0a5a0501002ed10f80c0a0a00801c001f0190c0a01003000e21f05814140160037806050501002c000f80c0a980500583e0b01814140400b87d320302828080172e07c06050500400e1f1300c0a0a0099dc001f0181414018230003e031801414016001c43e030282802c00000ec0605008014001f01814140133b00006052602802116
  | 7, 0, 1 => 0x7c16050512802c000f80c6a05050059361b0f80c0a0a00b87d320375814140170000c0a0a0080022c00018141404290058001f0181414040c307c4c0302968140170f80c0a5a0500528e000f80c0a0a250058001f7280c0a0a00b0003e0302c3c140160007c3a030282802cf10fa64060505005c001f05815300a00b0003e990581414016
  | 7, 0, 2 => 0x6887c06430282802e1f01814140108901c001f0282802070f30003e0302828025360007c06052d01002c5c0f80c860505005c00d10f80c0a010030003e8901814140160007c06050501002c000d87c060a0081d8001f019b0140103b0003e0302829180160007c4c030282830c002e07c0605008018361f01814140103bb783e030282802007
  | 7, 0, 3 => 0xc0a0a8900422c000f80c0a0a00a9583ebb0580c0a0a00b800064302828021160007c4c0b0282802c1f5da64060505005c3e0375814140400b8003e031a028020767007c06430282802e000fb080605050058000001814020008a801e21f01814140160007c06050500528c000007c14010387943e2601814140400b8003e0b0282808016
  | 7, 0, 4 => 0x7c06052900400c00018144a0a0200595e1f1300c0a0a00b8003e032d114140160006c06050501002cd12e07c060505005c00002480c0a0a00a87c4c0375814140170000c0a6c0501002cde0f80c860505005c3e03029688a0a00b8015e1f01814140160007c06050504c02c000f81414010f0458000302968ca0a00b001bc1f0181402006
  | 7, 0, 5 => 0x2e3783e030282802e9b0f80c0a5a05005c001f5d80c0a0a00b07c160302828020770f85816030282802e006880c0a0a008458001f0190c145200b0003efe01814140160000006053282802a001d87c0605050058005c01814140108b07c064302828a4017000000a0a020043ca00131240605050059c05c0f80c0a0a00b8003e260181408016
  | 7, 0, 6 => 0x2e07c06050514802e000f80c0a0a0c01d8001f0282802000f30003ebb05814140160007c0605050052ec000f80cb40a0081d800000d80c0a0400a800001f01914140150007c06050516402cd16f07c060505005c3e0302968140103b8003e0b01828020760f85806052d02802e000fa64060a0081d9d05c0f80c0a0a00b8003e030291414016
  | 7, 0, 7 => 0x7c2c030282802c1f0181414040081ddd0de0f80c0a0a00b801361f0181414016000003e032194802a005107c06050500583e0302968140108bb443e0302828a40170007c06430294802c000007c060a0c01d43ebb01bac0a0a00b801bc0302828021160f82c06050500422e000000c0a0a0085d43e9901814140108b80006050501002176
  | 7, 0, 8 => 0xd87c06430282802e1f55264060505005c3e0321814d80a00b80016030282808016000003e03050040ea004c80c0a0a020058000302828a40108b0003e0302828301160007c060a020040ec000000c6005050054001f01814140125b0003e0302828027960007c06050542002c000d87c0605008018001f01814140103b0003e03029b002006
  | 7, 0, 9 => 0x7c06050500422c000f90c0a0a00879800e501814140400b0003ec201828020760007c0605050050ec000f898060a0081d800000f82c140103a8003f0a01814140166f07c06050514802e000007c0a010007943e036d814b40a00b80006052d028080160f8980605050040ee000f82c0a0a0081d83e161300c0a0a00b8003e160581414016
  | 7, 0, 10 => 0xf80dd6050500422e000f80db605050059a21b0f80c0a0a00b80000030282808015001703e033602802c1f01814b40a00801cb81b0f80c0a0a00b8003e0302930140162e07c06053602802e1f0580c0a0a00801c3e2601814140108b8003e0b02828021160fa6406050500400e000f80dd60a0081d8001f01814144f00b00000030282808185
  | 7, 0, 11 => 0x6f07c06053602802e1f01b6dd60505005c001f4c80c0a0100300006eb02828080160007c0605050041ac000d80c0a0a0084583eaa1300c0a0a00b800060536028021160009806050501002c000002c0a0a020054001f018141418003380361f01814140170000c0a0a0084480c002e07c0a0a008798001f5500c0a0a00b00000030296808015
  | 7, 0, 12 => 0xf80c86052d02802e006f07c0a0a008798001f0e80c0a01003000064102828021160f82c06430282802e000f80c42050500583e990190c0a0a00b8003e0302968020060007c060a2c8040ec1f018840a0a02005c001f05814140106b0000005050043c1150007c06050500400c1f0190c600505005c36de0f80c0a0a00b8003e0b0181402006
  | 7, 0, 13 => 0x3e030280400a5c0f82c060505005c001f0181408010031703e9901814140176f07c06051c82802e716887c060505005c00001d80c0a0a00a8003e0505148021e60007c06430282830c000f80c6a050080183e03758141401003801441f0182802076000004c030281002a000007c06050c00143e260181414010038003e0b0282802006
  | 7, 0, 14 => 0x7c06057602802c1f01814140103845c001f1300c0a01003000001f05814020056887c06052d02802e000f80c86052d00583e0321814140129b8003e030282a240160007c06430282802c1f0190c0a0a02005cb81f01814b40a00b800001f02828020d56f07c0605053b802e000f80cea0505005800de0f80c720a00b000b8de0181414016
  | 7, 0, 15 => 0xc0a5a0500422c000f80c0a13008019bc1f0181414018238003e6101814140160007c06050545002c000f80c0b3b05005800d10f80c0a0a0c30003e030280400a560007c06eb0280400c000580c0a0a008458e2de0f80c0a0a00b801320302828021160f89806430282802e000f82c8605050058001f01828020708b000b81f0181414186
  | 7, 1, 0 => 0xf82c06050514802ef12e07c060505005cb81f1300c0a0a00b800b81f05814140160007c0a6c050043cc000000c0a0a0c0454000001828080103a800000302828024b50007c073c0282802c000f82cc205050058005c0f80c0a0a00b1703e0302828080170000c0a0a020040ec5c0f80c0a0a46005c3e0321bac0a0a00bb783e990181414017
  | 7, 1, 1 => 0x7c06050514830cde0f80c0a0a02005da21f01bac0a0a00b87c060505004007970f80c0a0a008000ee00018141404278058b81f01bac0a0a00b800000302828021150022406050500422c000181414040084583e0302968145200b800761f018140200678b443e030282802e006887c160505005800e00f80c0a0a00b000361f02828021e6
  | 7, 1, 2 => 0xf89806050514802e000f82c0a0a290058001f01814020003b3a03e0375814140170007c06050500594c000f80c0a0a290058000375814140108b3783e26018141401700000b8033602802a000f80c0a0a009f995ed10f80c0a0a00b800b803029b014016003a03e030282802c001300c0a0a008458000005814140108a8003e030500400076
  | 7, 1, 3 => 0x7c06050080022c000f80c0a0a00ba98361f01814b40a00b8003e0321828020760000c42050501002c1f1300c0aa905005c3e03029b0b40a00b800064318014140160000c0a0a0200400c1f0190c0a0a0081dc361f0580c0a0a00b86c3e990181414017000003e03008000ea1f0580c0a6c05005c001f0181402003cb0003e0302aa414016
  | 7, 1, 4 => 0xf80c0a250501002e006887c060a0081d8001b0f80c0a0a00b000000302810020050007c06053602802c002e07c060a0081d8001f2480c0a0a00b3443e030282802077000003e05050603ca5c0f80c0a0a0081dc001f01814140120307c06052d194140170f80c86050500422e000d87c0605050618001f0296814010f30003e03029b014186
  | 7, 1, 5 => 0x7c06050500604c000fc380605050058b81f01814140108b8000605050040e1162e07c0605050050ee1b0f898060505005c001b0f82c0a0a00b0003e0505010021e60faa806430282802e1f1300c0a6c05005c001f05814d80a00b07c4c4901814140170f80db6430282802e000190c0a0a020058001f018144a0a00b0003e030282802a66
  | 7, 1, 6 => 0x7c06051c82802c000d87c06050200583e030282802073f3abc361f01814140170007c0605053e802c006f07c060a0081d9bc1f01814140103b86c3e037581414017000ec06050500400c000f80c0a34050058e21f0580c0a0a00b8000003050040e1150007c06410282802c9b6f07c060505005c001f01814ca0a00b000060505004224b6
  | 7, 1, 7 => 0x7c060505005c2c000f80c14520081d8001f0181414013733783e0302828021170f80c0a0a0081d94e000f80c0a0a0085d8001f01b0c0a0a00b001a20302828080160007c0605053b802c000007c0639050054001f0182802073f3000b80302828080160007dd605050043cc1f0190c0a0a00801c3e9901814b40a00b801f61f0181414016
  | 7, 1, 8 => 0x1f0182802076530003e990181414186
  | 8, 0, 0 => 0xf80c8605050058001f01814020050f80c0a0a008018000302828080150f80c0a0a008458001f01828020750f80c0a0a0081d83e0375814140160f8980605050058001f05814140150007c06050500543e0302828080160007c06050506143e0302968140160f82c06050500583e990181414016
  | 8, 0, 1 => 0x7c0a0a008794361f01814140160f80c0a6c0500583e0302828a40166f07c0605050058000302828021156887c0605050058b81f0181414016
  | 9, 0, 0 => 0x1f0181414015
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 58
  | 9 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x383c78fff27fffff1f0e1c003600000f90bfa098f80f1fcc0d1a34fc9e450d
  | 0, 1 => 0x3eff0d1a6de8dbec1b00149037a0009f93ffada0d86ebcbe4fffff8360450d
  | 0, 2 => 0xf93ffffffffffffcc0d1a34e7e44104f93ceada6068d1a4000fffffffe040d
  | 0, 3 => 0xfffc00000de80befe4ffe86837a0009ffff75e40d800003e42fffb67e5cb96
  | 0, 4 => 0x6c00001ff97ffd8dbd1a3480000000f90bffff8207044b1f0e1c01b7a3469
  | 0, 5 => 0xc7c387000006e183e4fdd797c9e0292f93f7df60d800a03e4fffff83600009
  | 0, 6 => 0xc7c38201fffff5b7fffe3c69f7fbeff06c0820800000000fbf1e3fe3e00000
  | 0, 7 => 0x37df78f870e4be4f2286fbfbbefbfffc8a1b9f970e131f000007c85fd76
  | 0, 8 => 0xc7c387018f870e001b0c1407c9e7d7fc7c3f7e58201e5cb1f0ffff8001c380
  | 0, 9 => 0x6c00001ffffffffe4ffebf8361ffff000375e40006e183ff20000181a3c7b
  | 0, 10 => 0x383c78f66068f1effff20820001fbf2383c081a0d860a00000febfe3e1cb96
  | 0, 11 => 0xfffc82018f860a00e0f1a36ffffc380f93ffafe6deefbece0f1e3f8001fff6
  | 0, 12 => 0x340013f2111410dbd0000181a3c7f383ffffe6de81027e4f00007ffe0000
  | 0, 13 => 0xc103fffe00011434e0f1e3fe3e00000c90bffff9f970e10000df7ffffe4509
  | 0, 14 => 0x383c78fff21000031f0dd791c1e346906f405126068d1a7ffffeb68001b872
  | 0, 15 => 0xc7c082000000e1c8c0ddf7d80000292383c78db9217041304020807c85fd04
  | 1, 0 => 0x78fff279d5b4000ffff9c1e3c7fc7c000000d800a48c0d020480000000
  | 1, 1 => 0x36f468d39f972e5b242e5cb03618280c7c38709f2780003e42ffff8001fd6d
  | 1, 2 => 0xf93cfafe6068d1a4fbfdd7964844104f93ffada0007ffef1f0e08000003872
  | 1, 3 => 0x383c68d2606efbefff200007c9fc50dffff7df60007ffdbff2ffc26081c100
  | 1, 4 => 0x383ffffe707fffffe4f00000361fffffffc0013fff8f1fcdbd1b74fc9ff56d
  | 1, 5 => 0xffffffec707f0e03ff222827ffe0000c7c00001ff97ffdb1f0e1c07c85c504
  | 1, 6 => 0xc7c3f7e5f2790403fff20807ffe0280f93ffffe7078f1b7fff00020361ffff
  | 1, 7 => 0x6c3f7e5f2791437e4f020480000012ffffffdbf217f413dfd0000001bffff
  | 1, 8 => 0x3ffff8f800000fbf1e3f80000000f7f468d3f27ff5ffe42fffb63e1fbf2
  | 1, 9 => 0xc103f7e5fff91434fbf0206fc84410436f7050070780003e4f228263e1baf2
  | 1, 10 => 0xc7c08201fff80027fff22821f7e00000000820800000027ffffe827c85fd76
  | 1, 11 => 0x36f778d3fff8d1a71f0fdf01c043c76f7f7fff7fff80000e0f1e36ffffbaf2
  | 1, 12 => 0xfffffffffff8e1cbff2fe820361fbf6ffff8201ff970e0000d003dfffffbf2
  | 1, 13 => 0xffcbff080d80c1801b0014063e1c100f7f7efd200000befffffffdfffff7e9
  | 1, 14 => 0x383c000000070e001b0df7ffbfbf7e9f7f78701f27ff437fffffc27fffb6e9
  | 1, 15 => 0xffff8701ff900003040e0807c9e3469ffff05000d86e0000000206ffe43460
  | 2, 0 => 0xffffff098f87ee00000003d8001cb96ffffffda1010205be42fe827fe5ff84
  | 2, 1 => 0x36f76dd3ff97f410e0f1c390000081606c070e5ff97fe13fffe1c00361ba80
  | 2, 2 => 0x36f77dd20d870e03fff1a348361b2e0ffff0500606fffffc4d3ab4ffffc380
  | 2, 3 => 0xfffffadbfffee183ff2e1c07fe5ffe406c375c1ff97f590000fbf483600000
  | 2, 4 => 0xfffc68d38f87cf83e42febffc85ff96f7f468d3f2111413c4d22848001ff84
  | 2, 5 => 0x8080009f217fe10c0dfbf4e081c3800034001382070e031fde1c4fffffff6
  | 2, 6 => 0x6c370c1ffffffb7ff2fffb1c1e3c04f93ffa0982010403e4ffe8263e1fbf2
  | 2, 7 => 0x7bfa0000c7c305018f80c183fff00001b7bb6e9
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x185c50affc67f9a39e8ebd44f292850fc03f801cf44001dc8c7b3430d6458f
  | 0, 1 => 0x860f244ee4e3d9e007300cb81fe01dffe33fcd13ca6e9c067714ebcf296ddf
  | 0, 2 => 0x61adaf5ffce7f9e3f8cff344fef29d773bdefdee77bdfbc0006bd7ffff2857
  | 0, 3 => 0xfffe50a007f80ffff6bfec7cfff29dfffff74e1cc4758a3f00ff1046e70997
  | 0, 4 => 0x63a1ac51fca7f9c3f9cff3c4f092840fc03fc51ccdf58ffffcfffc7b19f668
  | 0, 5 => 0xffb3ffd13f3eef9d86b49107f1929c761adac50c44358a3f08ff144f2929df
  | 0, 6 => 0xe623ac51fce7f9e39ebebd7cf2fba779e5253af38a4a1421838003fff92850
  | 0, 7 => 0x1ac51cf475ebff8cb6247ff9fe78fffedbbfcf5f5ebf9e8eb147e29fc50
  | 0, 8 => 0xe623ac51cf5f5ebf988eb140cee29d7fff3fff0f3e1b7639e8ebd78000d7a8
  | 0, 9 => 0x86020001fffff9e3f9cff3c4f29ffff000124413c26e983f9494283d38fe78
  | 0, 10 => 0x185c50a030a0a143fff94eb8000d7a8000c000f0c0648800006a03f3d1d7af
  | 0, 11 => 0xfffedbb1cf4758a1c8f7b37fffffff8fc53f8a1fce7f9e1e9f7f3f8000d7a8
  | 0, 12 => 0x1ac031ff805b003f9c94283918f66f000daf5ffce5b163f8c94207f392850
  | 0, 13 => 0x61a1af5e0001163c0030003f3d10000018daf5f0b1c061c0004913ffff6dd8
  | 0, 14 => 0x7a71fcf1f8a4a143ffcdd380c2e285003ac075e30a0a143fffff3c4e29b850
  | 0, 15 => 0xfff2dbb030a0a1418086b140000018718105081c807500186822c47ec7fd87
  | 1, 0 => 0xffc67f9a00636bd78c282850e623ac50008000418886b1400c60187
  | 1, 1 => 0x73fdecf1cf5f5ebc06300c3cf29ba70e7a3af5ff8bca143f00ffd78000d628
  | 1, 2 => 0x79fcdbbef4e3f9e2797dd3800c60187ffbfffde00035ea39e8eb140d28ba70
  | 1, 3 => 0x7a7dfcf0e463d9a3ffc94287311d628fffffcf000035883fe8ffd47311d628
  | 1, 4 => 0x185c53ae30bbfffd86b000001d0d7affffe53bffffca15dcec7bf47b19f668
  | 1, 5 => 0xfffffce030bbffe3f94b6287fff29d7fff3fcf1ffe7ffe3980eb107201d400
  | 1, 6 => 0xe7a3af50c3591623ffffffc7fff29d0fe33ffde30b8a143fff942bcf29fe78
  | 1, 7 => 0x9e53fff0c041102186b220400260017ffb3ffd1f8a7f143ffc942800d6d7af
  | 1, 8 => 0x1ac51fce4a142797942b8c282850f7b3ecd1f8bff15d8006b107f39fe78
  | 1, 9 => 0x61a1af51fffdb162797942bfe012800fe73fcf030b8a14186b22007ff9fe78
  | 1, 10 => 0xe7a28b11fffca15ffffb6ec4f2f28500000030e0000063fffffe287f29fe70
  | 1, 11 => 0xfe73fcf1fffff9e3fecfff40c282850fff3fff1ffe4a141e8c7f347f39ba70
  | 1, 12 => 0xfff3fff1fffca143f94fe284f29bbf7fffffcf1ffe7ffe0017002bfffffff8
  | 1, 13 => 0xfe53fce13ca6e9c006000c073d1d400f7b3efd000000ebfffffffc7ffffff8
  | 1, 14 => 0x7a7c50a0c4435ea2794dd3bfff9fff8fff3fff1f81ff01fffffffc7ffffe78
  | 1, 15 => 0xe7afaf51ff44a003968eac439def668ffff74e13ca6e1400000003ff29fe70
  | 2, 0 => 0xfffffce1ffe7ffe0000000380000187fffffff01098205ff68fec47ff9fff8
  | 2, 1 => 0xf633ecd1ff47f0006171428000000079e5250a1fc07f883fffff384f01ba20
  | 2, 2 => 0xfe33fcd10c075ea3fecff344b09b260fffffcf0e463dfbdcec7bf47fd9ffe8
  | 2, 3 => 0xffb3fcd1fffee9c3f94ff387f09fe609e1374c1fca7f9c00006bd400e60010
  | 2, 4 => 0xfe73fcf1ffe7ffe3f00fe03fe01fd87fff3fcf0c341162186822c40000d7a8
  | 2, 5 => 0xc000ff807fea1c8c7bf430d0d7a8000c000fc8075ea39ebebd7fffffff8
  | 2, 6 => 0x9e5374e1fc67f9a3ffcff380c2e2850fdaff800c7435ea3f17fe287ff9fe70
  | 2, 7 => 0x7bd92040e7a32441ffe7f9e3fec94207f39fe78
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 317 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 317 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 317 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 317 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 35
  | 5 => 1144
  | 6 => 2578
  | 7 => 411
  | 8 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfedf6901f6295315f4aab05fdf5bae84d53c3910ca990392ca595ee6c604982cbb627323aca607afa51d768d97cf5ff0976521059161d164872d18c286dc69087fb9a53a746282f5727d493f6e5e0d6f6d440b5a6cc430e05cdbc74955e1a96e5374da404b65ebc53cbd45b82f941bc32b70d981266778fa219bb60a1f8ef8281943138610d6c425054cf78d
  | 5, 0 => 0xc94a4800c776f4e0c71fe630c3dbe890c39d32b0bc7c4620b7eec3a0b5434780b4ec3bb0aeaeafa0ac1b0090ab17a120a71f0270a30e0060a06498509e5864709e53e8309b58589094c3e91093d2c400937afed090bf6f308fae56e08e9fe6d08d8139808d8015408b19c7c07e0b3ec07c2485507b27ea007805d56075779b70714426e0703ebe106ba4eb00697e8c50697cbca05bdbc1505952dcf05750e7b0500253f04ef3d3504d3394804cdf2990416cf1b03dc8edf038bc538031214e202fe676b02b776260293c011025dc5c70217a50701f6885101c4e5f9019519df0171183e01168e9e00eab8c500bd834b0097e63e008cf76700541227002a5a39
  | 5, 1 => 0x1caf6bb31c6bd4951c1f4bed1bcd87f21b78658b1b45cb371b28fcef1b1d551e1b0fa3551b0b5c4a1a9a26e919c00d4319ab081c19998497198f4a7919844d93193e80d2193c6d4518faad0318ea7b9c1886b13918541d7518467bab182c6dd51808b74c17f8b54a17f20b8417b0d2531780e743174acbc1172dc58a16c7dde316aad09115f62aea15ef2deb1572a7d613a9279a13906be1136f473212b6e03a12af4a4412a81bdc12590d5d1215d61411e73742119bafb710529e37101af4510ff1b9090f9893430f91a05d0f72b8860f53f7570f45a2240f3ba1bb0ede3ca00de343b40da567fd0d638da50d3b990e0d16131f0cdd4cd50cce44630c9af338
  | 5, 2 => 0x2d0dcf0d2cd467172c55619d2c123da02bdb6a922b89aa1f2b1ba08c2a69f74c2a49fb4a296eae57293da60328febe8f288871c128855949282bc53527dcbb4227b9bfe1278d35fe2732064126f2f41a26f0087326e7248726e003c226b547922684bf6e256567d725500662252211be2521d7cf251faf6a2515df9724fbd6c423f295cb23c7602023b1a74c235b07bb235a70ec234837922334892d22a0fcc722181eca21e40fd621ddbcfe20f794a42076bb91207475ff206c7e23200d9b281ff1dc1f1fee53951fe0f0a81fdf0e471fc85a661f87dcae1f7f21bb1f16380d1ef43fc51e33f1491d9b54161d87fccc1d85073f1d19b67c1cfb4ef21cb82c3b
  | 5, 3 => 0x3b12b7d23ad4cd583ac89b313a5e12073a5ced543a34a7013a10439039ee789139ab8eea39a105bd3978e33e39465cfd39331ebb38fcf89138e615b238dc9ae438030bdb37bbec9637896bb53771c1593756f543371b84b33709acd336d0cdc336846ebd367b9446361cf60a3607af0535ac43aa34c76a0a3401980b33b81136337903bd333ab8663333773132fa45a332f3ca5832b6a42f322dbf1e321e902f31eb8328317c0cbe316b2a793158b515311bdd2930ddff3030d891ad303c36fc2fe84e0b2fc4e0e92fb772442f9a20792f7a547d2f6c4d1b2f525ecb2f3c7e9f2f04f98b2e6706692e505df92e29117d2e274e6d2e10e5d82da684f32d0f6c91
  | 5, 4 => 0x4ac8877e4a7254284a600b224a465f1949afec5849aaa81e49a95ba1496accd04959076c48dbfde8488542c247bf6322474c9c4c472e25f746c07aba466d415d4632f94d45eef2964566479544d5a9a4440319934398c8cc4393fe12438000444366fbe14344a0804290ffba4271024941d238bc41bbc4a94180465e41400055413159454122b40e4113ce624101cad440ae1eee405c071d4059d496403d9b8640048fd53ff180de3fad34fe3f7b33b63f7921023f75ef7c3f74c4223f4f968e3f47ba243ee297bb3e51d6f23e1385703cf96d553cf4bd783cb8897a3c6c4e583c6277c03c5b39773c48f33d3bd29e293bcfa4bf3babeeaa3ba4db873b1dcee1
  | 5, 5 => 0x597b165a5975997f592789f05920433558f75c1a58f4c9ea58d6999158672148584d6a3b57954a12570e9d0456f2bbef56a02b655674c9ae55fbe9e555e48183559d22f15577f0d2551fd88e5486402554171fcb53cc006e537f65b6537bbc57536bbe245336d4aa533586df5324512b531f03dc53054b7f52b9fb6452747fea52537348524e2ff252210b88521f09f251d07d6651b6159051a3007e51488ada513950225074df905059d65f501d7ae44fd555984fb825514fb28e284f6731104ef2d14e4ed383dc4e8221ab4d9bb4834d8327ea4d7085b74cf409844cb175504c630ab84c4ec74d4c1ccbc74c06f15e4b6449454b49c8e74b4887044ad8c72c
  | 5, 6 => 0x68312289682a78c3682842126827ab43673cae4a6714db3466d73a8866ac8af06663bc8b66279b2a6623efa26606478c65cc0b8665a5e689651fe8b16519ecaa64b9627c6471a6b0646e58266428a8eb63304a1f631d67a762e0a6b562868bef627600846254c6aa62187ae461f99b7e616cd62c613af937612db623612a301d611704df610c0b5360a9cad6605c4ccd6054d5566009783e5fca0d9c5fb9937c5fae663c5f9a88c55f80e6155eebd4795e5c84d05e3a40575e2e0e305e0bbb295df8eb195de19ec45daad2395d7a5ebb5d3ee0255d13b6025ca3ceb85c7336545c6a0ad25c0884185bd18eea5b780ae85af5f5cf5a2b1e5159edf2c8599be9b2
  | 5, 7 => 0x762c841675fba60575e1ee2e75c5522d75bc33d875a44ec1754e4cd675342909751cc2fa749441e273ff2b1d73f5836d73c83a7773914d7c7382ede3737a7e4273751bed7368a1d67358b0df73549e85732fe24e7321e0de72eb7d7b729a80ec72617e02724b4d54721929d6720f1d5a71dca6e870f715c170ea084870e881db70e143927095d4d970657f207058a8446f98b3276f4ea54c6eaa9dec6e4a0d926db928d66d1c736c6d155f576d0c52006cc253c26c73d6186c1e52eb6bd736ee6bc02e716ba18ece6b6c81886b5841256b0137bc6aff70676af3a29d6aabb75a6a943b576a2c61c569905c28698e0d3569546595687db5f268753722686468b5
  | 5, 8 => 0x83174cb78312ec1682f1d7958209320581e313a281b1045c81162d948114490e81016de380a236b1803afa557fffdb737febdb3c7fe658e57fb5a5867fa207af7f95d5887f832a7a7f5bb9ec7ee6153d7ecc1e1a7e7834a27e51a65c7e439aba7de755a77d8faa457d649af07d5365c77d102e7e7cb294b97c98c5ac7c7656dd7c5ccf197c5af1287c2c2ba07c152ab97bf5cdb67bc2175e7ba1b7957b6f913c7b4263a47b214e787ae32d727a582eee7a3ae2a77a3a6bed7a13822079ec51b079cd6bc97913a3aa78df568e78c4981578ae500d786bd2d778519c727807f2bd774ed21e7738d44076f70c6476ebca8676de1a8476dc54b476c636d0763c43c8
  | 5, 9 => 0x936569c592b4184b9286c56c926aaf6e92439eb5923d35cd919eb203916c15de91515cf7904d4bf18feb91488fd2cf1d8f885c6b8f7434a48f1a7bd08f1a75698f1956e88ee5c27a8ed3e71a8ea285ed8e7d26af8e3807278e0ad2898df90bb18dde71198d819b988c70f5fa8c5618148bf12d928bd60a768bad0a8e8b4ebcc98b3123778b2b11558af9aaa88addaa108acfdfff8abc2ced8a4a082e8a008c05891acddf88d053ea88aced44889300a9887f5fa9880ee61387d1c80587aa80ba879c11598714730c86fe0846864d2a8285947f538553a3c98547d22b84ed8abe847c77de844b6a5484486e0d84454048843249a1843059c384199c3e8341fd34
  | 5, 10 => 0x9e42d3d69e23e2c69defa6039dd0ee6c9dc496719db5fbc49d97d4949d7091849d554f129d133d289cf908dc9c73307a9c6f0f2b9c248c089bbff6469b7315619b5f2c4d9b48673a9b44aa669afa8dc59ab115f89a5e96779a5327d09a229fac99e5053b99e3155d99b1be7799a5f2cc997114ce993f6c979921a6d79903374698befcd398bb559d98b3bfd598b12d4198980160983f8b2b983e05cb9838f87b9800106097f7bdb597b6543a979b5d2e975ac2a3970c960a96ec444996a5ae9c963392a3961645fa9602f52195fd679b95a5cc9d95953d65954417c29511533e94eab53b94c737d394a2c537944a0b3a9443876c943f9d9793b9997993abba66
  | 5, 11 => 0xab47d3cbaaf6d35caaf4d581aaf3f01baade59e9aa830ce2aa2a967caa123b3caa0105c8a9e72701a9d456f1a9ae0372a9a46dc0a92fddf0a91a4bfda917db99a8b40c06a8b0e1c0a8537a75a8509d18a844ba00a8398106a70c652da6d1576fa69afffaa6235fdda60d2cdba5e43f36a587d80ca57d1fdca5697f01a55321e7a545ed0da50e0bf3a4b9bd67a48506e9a4599ddaa3b2afcba36e92efa365cf09a3555282a31834bba2f268a3a2c62570a2a6acaca2930b8da2347cc0a1ddfb08a1d82a64a14cc8a6a14070aba1397adea02670b59ff28ba39fe774499fdbcde69f9f9e4f9f278a5d9ef4cfa09ee5935b9ebb2d1f9ead19b79e8f04729e475eb7
  | 5, 12 => 0xb9cd6f17b981e53fb963fe44b954bb3fb95328eeb93713f3b902485fb8ada461b87f5ccfb7e6972ab7ad5e91b795b685b782c4f8b7484ef4b73e1821b6ccd5e5b5ac6ac3b556f63eb5213178b469d263b41bdfa3b3eeccfdb3d68d38b3d08f6db3c53155b3741e9ab333bc06b2e59a62b2d74e17b1dbc20cb1566d3db0d0df91b0982508b05f78ffb041e57daff3bb96afd668f9afb95354af8b6765af87da89af803e3daf3edc37af1b1b00af0872a4aedc102aaed4b7c5aea97e2cae8e567cae8c0102ae8719c0ae6aedb7ae642c30adac6d3dada2784bad9c1341ad6018d5ad139652acb61d13ac92ff75abeaae68ab87eba6ab7a7998ab6e3380ab593fbe
  | 5, 13 => 0xc8074d3dc7ffc392c7dfa580c7c1e2fdc6f73681c6d0b608c6726352c64817b9c5f6c5a0c5c378a6c5184bf0c4f174fec43ebc9cc3c26647c3a07f84c36bcc95c360868dc34ce748c317f7fbc3137995c305114ec2dd4d63c2b48ffec2ab95a0c2ab1ddec282cfc4c205a999c1da0eadc1b4ef62c132197bc10e65f5c0e238a2c0baa434c0b4d6c1c08f51b5c078b027bfd4822abf77f505bf55ea1abf0d34e5bed11bf9becbb181be639f5abe3fc798be32609ebdefbe51bdb5dd80bd851cbcbd4a783abc58a7f0bb8ec004bb841261bb195ab2baf6ae0fbabcbc5cba896e2fba640ca9ba2d6f94ba2c2f35ba1b872dba0b219bba08a4b5b9f7ff84b9ce9e00
  | 5, 14 => 0xd5661b9dd4b72225d464ad75d44fe6e2d3ebdf9fd3aebc0ed3a7587cd2cc2957d26de5a3d23c05dfd2292367d216f84ed20d739cd1d41b05d19774e0d19247afd18005add13e3051d1183ef9d1133626d0f93a95d0bd7344d0ab9b57d045ac4fd0113485cfe22006cfa6ea90cf052cb9cef798fbcead46cace5c465bcdfcc61fcdf71ee9cdd7bbaccd609298cc9550efcc85ce39cc726b19cc53e3accc40ac2ecbeb4a79cbbe5bf1cba7fe7bcba4501ecb9ef405cb99f842cad73616cac372d4caa19528ca693b97c9da59f2c9d95b21c9b0d7a9c9a856fdc9729fdac96f6efbc961c151c9395c04c8ed4b0bc8e055ebc8cca2d5c8ab600cc850fbc7c82319cb
  | 5, 15 => 0xe7450349e7068214e678ec94e5d979d1e573d66be556e9ace51c873fe4b4aea0e497ece1e47f23d0e46cd8a6e3024b27e2fd125ae2ec858ae25c40e2e22d9c9ee1e0777fe1607c2ce13c4982e0ba53aae0a0246ee05b7550e054b19ae0222d88dfc7c81cdf8c1a48df255b74df19f18cdef088b3deb23f92de05f16edd8c372add7553aadd281567dd2352b7dcd6ff52dcbe0f54dc4b3e5fdc422c3edba9813adb887fdbdb72e8f3db6990b6da9f3061da941b16d9ff5e5dd9829d19d943ef6dd930a5e2d8fb9e0ad8f00f48d8d333b9d8d12870d8a9946bd8973bccd894d366d8642a2bd728fef8d6f65520d6ba86dbd673a993d6087113d5f51104d5ccec92
  | 5, 16 => 0xf48eec5ef478b474f4659103f440b620f423977bf3d5acfbf39c2d68f36c4e4cf36b039df333b5c6f32b602df3113736f2c5dc4df289baecf27cdb11f23af87df22f3d77f2229ecef1f30739f1d1cca8f0c9fc47f0bd6262f0ae0ebcf08ac8adf07dbd2ef0150e22f00bba38efc40db3efa62738ef991525ef74c7bfef317dcbeecbd261eea19148ee917b45ee354f11ee25eacbedfd1847ed8c4fdfed6e2b15ed6cc8deed2e9edced06bb5decc1a277ebf0e207ebef7cb0eb366f15eaf4733deada6732ea551263ea3161e8ea132764e988375fe974c995e95a1416e9364afbe9140821e8bda5fee8850d4ce87dbeefe8296198e7bfa2fae7a42f9be778166b
  | 5, 17 => 0xfffa409cfff36d3effb48858ff9ce859ff502d89ff4aeaccff279f43ff147d69ff0ef439fec6c3bbfea3bdfdfea35af6fe60640dfe12cadcfd7adeb8fd04c771fccb6cb4fc95d30efc666e48fc1d8406fb8eccc6fb60752dfb46a896fb14165efa91d585f9e679e2f99a0679f9777f19f964dd89f9325f91f8ca9b1ef8957b67f8894918f85043e5f84f7105f80f554ef808513bf7e690a8f763577ef6d7a130f6b52cf5f67948c4f6250348f620a644f5f5a197f5f27beaf5dde5c1f5aff57af5a9ce4af5a71243f5a2830df52f426ff5213e3af50f1fd4f5007624f4f2e6a1
  | 6, 0 => 0x664df170663b0240642b82606289bd10618b573060de89705edd5e405b0b03b05ac37af05a43ee0058920430578eca7057047e905483f020546449e05237d170517f4bd04ef4e1e04e1bbb804d48af704c01d730496729d048f495704784b6d04519789043e5b7b043c24ca043b779204362bd20431f078042f0bce042b9c2b03d1223d03732ac5037004570364a72a036002250336d243033350e503138d6303110f5002ed9b7902b3f8ad029a8661029915590292e66d02705c5a025ffa9d0245d7730225c2b401fab9ea01e69cb301df929b01dd84db01c0ae8f015176a9013bd270010b1fbf00f7b9a500e9e49100cab9cd0067e1b80033471e001d64ce
  | 6, 1 => 0xd1e92700d02b7ca0cd5b6210c5fb18f0c4d24140c3ac9150c14f5d50c0bfccf0bf2d4d40be223f90b768e190b60ca540b4b2d6b0b04c0d00afd82840aea6c850ae321810ade87150ad595070ac433dc0a9c9a5a0a80f2340a71277e0a6110d40a60b3610a58840f0a09a3300a03e2b509e2bbbd09e0b95109c6edc509c00d9a09a3511b097b66250974d4bb096213a9093d2c4009353a7d090d6eb408e4a38308d8769f08beeedb08a59c1d086a275f083235a308265544080aacd907f5eb1507d22e9807c8b25707c0faa807a337bc079b5dee076c23dd074b16f90736c0620728aace072394f506efd96a06eb4e7b06ba4eb006ac1129069d02690696a89d
  | 6, 2 => 0x137692ce13711278135bcc22134f0d69133c9b871337f34112ffbc4a12b9fd4d12b0f5b912a8ee77129dfe451288ee2a12564ce2120ddd8c12057a171201859111fd76cf11f9edd011ee436511a013d9118433b6117fcf9b117e42c9116b79041149d73610de97a010d02a8710c351f4108c470f107171411070a54c105d5473105287fc10347c5110273c72101d20e21008f6b60fe263470f8dab670f7cf7a40f67519f0f52320f0f12129b0f0ed4fc0f0d163e0f0bfb1b0ef028e60edcab7f0ea7aa9b0ea5cec30e97e0e60e2b955d0e0d4f5a0e08ec7a0dc07dda0dc0757b0db94e030da335370d94723f0d7021030d6be9a80d59fc0a0d58dd070d2b81f7
  | 6, 3 => 0x1986eab1197de8f81949af15191b5bbf19142d2018fa2dda18ec160a18e7cd6b18aef6d218aca864189da5cf183acace181bfa231813da52180e40ae17fe296e17ed5e2717e28e2a17d907901792c8a717614ff51754a7a1174acbc11743637d173153cf171bb45e16f5309e16f24c1216e0048016dbe4e816cae2ff166c11a61617eedd160cc7a115ef2deb15982d79158f09cc15851dd9156fc928155c7d9a155b540f153273ac152a45d114f2d7b314e32b0914e17f6b14dabe7614d7b51a14d025c214b338b41495c976147fb58f14731b461463a74f145d2d56144dd23714471d4714349938143340301424f735141bd5751419b8051406f3c513f52d3d
  | 6, 4 => 0x1fbc84251f9db1c61f8726571f7108561f55dfec1f2b2f6f1f2ad39e1f2790551f16380d1ef2cb391eed030f1ea518591e8bef141e69702e1e50a10f1e3bac671e2ba0b81e29e5df1dfffae11dedd7871dd985731d8a038e1d39514a1d2aadd81d11a3431ceeb5ef1cebad9e1cd6d2541cd1c9521c9ff0f71c93a1ae1c817a7e1c6200b61c57d3141c37d7fb1c27b8bd1c2455471c204c9e1bdb576b1bd0cad71bc319851ba036781b9dc5711b716d8c1b6f9ca41b4ac88a1b3ab03e1b20c7401b0358021afbc8c01ae9aed11ae49aed1a9a26e91a93696b1a848f5d1a72d90d1a6f18581a62bbc91a506c611a017b3719fb385f19e98d6119d95e77199abba7
  | 6, 5 => 0x2611cae62610100d25bdec5625b95ee125b71e3c25951ee1258fc2bd258c480e2588c2602583c699256f68e0254f218d25445bf72535f11e2515df9724f7decf24e9217024daf21d24d52ca624bfd1d824be2f9b24a93af3249b183d2497746b248060422463b43424588a5d24133d5a240de2eb240d8b8823a7934e23733974235ed6af235c447b2356c57f2346e147231647112313128022f7a82222f10c1322e05a1222de71be22da6bb022a99ccf2243e26921ed36e921dcc1cb21c6893b21c51df821a8620b21678681215f04ed214bc1e12115b8de2104986a20c16ce4205f4d0c20462c59202fbf561ff68fd61ff4f57a1feb77841fc5c33c1fc3c26e
  | 6, 6 => 0x2c7d9e992c56ab272c4aca1d2c4520992c3561912bf650ec2be4164f2b8bf5ff2b8bef982b5199d62b4880a92b42ebdb2b3724822b25634e2b0f472d2b0e19942b0390432b00d0ed2ad4dd982aca1db42aa85f2e2a7c4cb82a5f920c2a5cda2d2a51d5e52a4be9df2a143dd42a01ccb429d57b0529bbdef929af50e32992f3a6297b3eeb295db26d29141a6228d3472a28b5b1fb28ae69ed289e87ba288bb7aa2877e84c284784a5283a92522815f09727d1acb627c0ed4627bebc3027a9ec9c27a8099527953554276b24d72729d2b426d4a99926cf288c26cd6db326b5479226a62d4e269d4de2269c9586267fe363264f9a5c263150fa262f66e02627e4cb
  | 6, 7 => 0x32746f5032559be532519b9532472503321bd09f31f6994c31f5e56f319d99df3182cd6d316e5f79315e8b563152f94b3139c50d310730f83100485330fdd29c30e4729830b117c630adda62309f4467309597103084056f3064780430296d853020bb00301e15163014fc943003fff32fe39c9c2facb0e42f61f1a42f2507772f1339232efbc28d2ed1494c2eb518e42ea1a60e2e9aa8242e9a8ca62e71161b2e5061692e3b514e2e2c4abc2e099d422e0794482df2853f2dbe63ba2daee8682da416842da2906d2da03c8a2d8b7e212d7ff8962d5907342d56fdb32d49553e2d3e56632d2c60c42ce584b82cde55712ccea50d2ca507ac2c9d616b2c9a21ca
  | 6, 8 => 0x38386ec038338c0537f60e7237d83cb637d3d8fe37cc19e2377f2b0437730f05376c07f43758a0b83756f543375465d03754094336b7540436965d4c36920d293691b31d3673b32436512b28364af261362339013610233435f8e7f335f5a7f435e7b92135dae29e35c5a12f35a93a2f35a803f93574b175353ed7d8353dd47c353077023522a7703513018234fa32fb34b1055a34a462df3497bce434868e8734637c9f344cfe7a343f475d343eaaae340cd75d340a509434073bd23406855933f90cad33eec38a33d80d6533be143a33a3cea33399ef50338293e133531344334be3fd3343e39a3333773132d3405c32a50cd232a171893289e9293287c029
  | 6, 9 => 0x3eaa30213e5b67f63e4f75373e49a4933e0d4ad33df8dc6a3de09d913dc9c80e3dc197cf3dad1d9b3daaf50d3d8ece203d67fb903d60ab5e3d5ac52f3d5665d53d5453633cc996263cb1320b3ca4834a3c4f51203c3ea87e3c3888bb3c22e08b3bfb0d3c3bf169653bf165523be2227a3bc184153b49ff043b2e37d43b1e93e63af41d133acc6e253ac89b313aa0dc143a9868653a3a53b33a33b4c03a0e2e943a0388bb3a01d00539d640f339ae5ff139ab209239a98732398e074e396c74f239589ce03940cee83938a8d5391cb616391c7cb8390ceb9438f3b8e838e9325f38e4aaa938d6d8eb38d53c2738d448ec38c0c70e388d54ec3882f1e338584ab2
  | 6, 10 => 0x45b548b0458ae9cd457eb7a64548f02b4535ec66452bbe51452392f244b6342f4489945a447e19b544686d62445f6f7a444d63be43d192ba43951abd43932059437f98534324b8bf431deb01431ade2a431901b142fc10d842f73de342f19a6e42e8a1c5429af6de4294da0c428d035442689bc842210f934220337241fb1dfc41f0a53841d9e42241a679fb4188c1e54169a6594167049f413eab32411edf4840e33bd44062a5d54061416d404e49aa4042bb953ff7a8783ff544853fe00d1e3fdc38a03fd9bb9f3fd749383fd137863fa373bf3f7692da3f63e2d23f4d1fad3f4a3df73f47ba243f40ca6a3f3e42403f2c17733f1d5b413f1826db3ed1f0e5
  | 6, 11 => 0x4bb75dea4bb056664b9420f54b6e0de54b64397b4b0b41fd4aeff2e24ae89a7d4ad7f59e4ad5fe724ac220864a9023c44a4e74df4a1de76c4a02a94949c04ff549b9f76c49ac97fc49aaa81e49a52f42498b798d498510814975830c4920a53548ff6b5b48fa91e048e74b9048e2c85248ce0ab348b79b02489b10c64881335f4847ad4048272aea482544d7481aad2a47f6507147e1d63d47dfadaf47bdfd5c4788d3004786c8a6476a423f474b5a80473cff174722fdcc471c606646f2fd0b46edbdb946ec485246a7f74a469950434696769c469194cd468606aa467eb255466d415d466697ff463eadf046359f6546261df44622d3ba45d2b7cb45b85078
  | 6, 12 => 0x517948025171b7b9512422d95103270c50ff824c50ce08e550c9518450b93b9b50b0460f50aa9488505e32f450321f92500a7aab5002afb54fef61944fe6705a4fe384424fe311984faf070a4fa4d6cc4f887b6f4f6aa5084f6731104f4ba4904f1b7b1b4f1921214ecdcc364e94281c4e8a0d004e54ed4b4e50dd804e4f64c94e4d3c3b4e2b8be84de55eb64dd7d0cb4dd79d914dc7e76c4dc356974d8640f64d67988a4d513a794cdacfe94c9f68ef4c93ac804c8ec1674c8433894c7b51494c7936224c6d9a1c4c6898454c67375e4c66e3a84c5fb0ae4c52d1e34c36a1ec4c2ed2744c25c57e4c17dab44c134d964c1113e34c079e4e4c0581404bf12aa9
  | 6, 13 => 0x57715f4357647bd95761180d573d8064573b9771572846a956cb950156bde1a7569da964569c8b9056832b8c56664a68565fc1da564c935656287e325606e48855e50f0855e4a4ee55d8339455d4bf9c55d3997955c6356e55ac9802558c7739556b85ef554f6acd554c2562551f1e90550d7fce550c351d5501b6a854ea5b3954e24da654c4ef5e5494c3c45493a54354206d4c541ed8c0540730b453fd9cbd53d382ad53bd633d53b9c92353ab9804538c6ae15382dcac535db0a7534617a1533565ff5334a87753322eb45325cd3a52d626d152c700e1528569405224ec76521de4f25200147151ebccc751d59c2551cda93651be297251b5d46851aefe8d
  | 6, 14 => 0x5ce473a75cc8b9795cba21e25c865a945c56672d5c529d945c4f4d8a5c2e13b05c2dad305c07d4df5befb5145be864e25bb5058b5bb39c3c5ba44ac45ba325665b80af095b7d437c5b16f4545b0f668c5ae4feb15adf94395abe661d5ab570fb5ab141c75ab0f8d15aa3dacd5a87ab0d5a52c6e95a3d037f5a3c4ff45a288e665a2757af5a1cc7035a1b28fc5a1964a059f696eb59c0120a59bdc1af59bc7fc259b0854359ad41fa596861d95966f184595e5af25945dbf358fdc3c458f770b158f3370658e6f25c58d652b458c2679458c15e0c58654481580fb533580113c757f58c9057df464557c0103057b46a9a57a41dad57a2a2bc579c512c579754e8
  | 6, 15 => 0x63abda3e637508c66352a3c0635202336351c964632c138f630b193962ffb6df62f7203662eb0b5a62c3f5b962c36fa262c15b69629ba23c6294c3f26294660f627bb88f62446dd5623763e4622d68c861c0daf561af845961a3e6436169b1306122ff8760c0382e60a9128b60a891c260a495d3609914646095c1b26011f9b36009783e5ff5b7315fdbb6be5fd924e85fd2981c5f9423af5f60a3c25f4795795f4013645f3ff98c5f2ff6205f275c4d5ee600e35ed2d30d5ed005655ec872b65eb2aebf5e97d1415e7723c85e434cd05e2e0e305e198c515e09dfb85dff9e625db524615d9269495d6197275d45fc335d3e4bb25d2650f05d0363f15cf6ce0f
  | 6, 16 => 0x6a4e82cf6a3691936a3262896a2402bd69fbe99b6996699b698d0c2f69821c5469762fd46964aec2693f61486925c4b468e3e54868cb0d7368c5e9e468b1fc6168ae632a688d45ed6874cda568548ee6684ee990684073cb682a51de67dcaf5867b2d6bd677445a16769c10e66dab5c666d7558c66bb133666b3c9396695dfaa666301a9666183d766505c1c662bd7b8662550126613e6ec65fb51eb65e0e92a65d9036665b1934865b04c8965a419ea6594f8d2658682926575a409655e10cb655792666554e91f654f3c7a6519ecaa6500871064ecbd9864cff18e64ce36b564a6390c64a41e316464de7f6432baff6421cea56420fcd363fff7d563f4caac
  | 6, 17 => 0x7130a46c712a8d6570e881db70dd6c9770682c95702efd15702a957e7017e5a06fe9a6886fd0091f6f92c96d6f8db05e6f8bb5fa6f89a1c16f7717e56f4ea54c6f47a1236f367d346f2ed5236f20099f6f0c402c6e9a9d966e7eedcb6e7419a66e640df76e48274d6e3b71716e312aad6dfd2ce96de7fdbd6db314ae6dae51176da3b4166d6ab4c46d58f2016d28a1c26d1f6a6b6d065b786ca34cf36c6d183a6c68e0776c6025fc6c4f30ed6c4691f26c31bb536c12b7dc6c10cd336be43cfb6bd84e7e6bba83c06b8c9de96b877b366b7b1b2e6b1cb35a6b17bd386add4a646ab9cab46ab335c56aad53146aa0498b6a83b4256a694e416a6259386a5f52f4
  | 6, 18 => 0x78147fc57805deee77d957d077c3088977b5d474778f0ba9776eabe07756106777145f5a770d051476fde26376d8e6f276d5bb2176ce0da776c323a676a7fdce767716f7763d97ab761754db760057f975f7304d75d4341275c4b54d75bc33d875a40bc0753b0f24752a84957529471774f8dff874e8015f74dfdeb174a13adf7480d3d0747db29374656a02743e165d74064f5d73e7518f73d1275c73cf4bd473bb450c73a7b608737aabd973549a7f734be359731dd7b3731d9bc07316c80a731204867308fdf972f94ceb72e523c272db0c567251cb8772470d287239162e7202092471e4d2ad71e0cf4a7190885571724203715a565f714ad8f0713d1090
  | 6, 19 => 0x7f162ddf7f0f2a6c7eed90607eed86237eb9dba97eb4797a7eab3e337ea9835a7e667ce37e5bd8737e07ab5f7df394e07dbbf3e27db5bc987da39ca67da1c2f37d9af01d7d809bfb7d692b8c7d502c3a7d12b4f97cab4ef27c8f18667c8d83fc7c8480f57c78d2997c6dced07b96d5a37b8599947b848e5b7b4ee99d7b393e2c7b0042dd7ae0cc6d7ad7c9307ad3bdc97ac68b0c7ac6224a7abf87967a776b9d7a6c2fa37a61aa097a19de637a1544947a11ab9479f82a8c79eed6eb79cfef9c79cb60e579b3ac2a7997a36b798ca74e793c4abd792fe1c6790be50578f1ea3878ee1f3a78b3a66d78a547bc789d9796789b1500784e5dd6782edfd27824af42
  | 6, 20 => 0x85947f538583bc6b85505a07852f202d851c230784fcb60b84f6d93a84e938ce84e3e5cb84d40b6f84c5da1d84befbc684a82d25848f2d80844d5930840e858a83fb34b183e9909a83df523383d6ba1883b745b883b67d78839f2b3c833d4ca783311a818328a24d832851d28320c26b82fada9482dce69482db5d5c82ccbb3b828ccf4c826787e28261afec824f4f2a8243af01822f41f28227ff868209320581f6ad4781d69f5c81c9759b81c7eef281c2b0bc8196f895818b668a8187b923811c8b7780f7dc4880ddd3b380cea1e380af5cd180abcf998072504d8070fc6a8033d1dc801c09db7fd47b287f9efda87f95d5887f5dffb97f4079e87f2d989a
  | 6, 21 => 0x8c2394268c20a6848c0a8f548bf7695e8bacf7dd8b7113fb8b63b0f38b56c75a8b53ba8a8b4d05908b2aefdc8b1d6cd18b0f0e208ac9fa2c8aa5ce2c8a9281028a404ee78a3455288a162a8289f056ad89c874a889bb0ef089a8f0b589a7abac899ea90d8980ab96896ca201895eb4bf894af97989360db78924a1b6891acddf891a9e1588f7575888c1c1b288bd0565887f5fa988625c368833a9b487c94b2f87bee91587b79843878089a38765ed6c87656ad4873d1d23871dd8fc87195e2586ee49ea86ed849386be98d286b73c6386b042d186a2dc178683155d864fda3a863d0f8f863bde83860be58985f62a1085e1a76e85cb8e4585be3aa2859b2726
  | 6, 22 => 0x92ed4ba092e46e7292dc2d1392c90fad92c5709392b47f7092a4d7e892967d77928f8dbe9264f7ea9223d5e3922202d192065ea291ee814d91ea2d7e91c980f691c7c61d91c437bb91a0bc9e91516de091223d3590b3b74b90b151ce909511aa908dbbed9069c14a902dcbfa8fd54a878fd3bdbe8fcf85108fc598fb8fb888058fb554ab8fa338c98f9c50118f82ab368f7ba52a8f5b40ab8f3c5aa48eecee358ee007a28eae9daa8ea91e798e99a8fe8e91f7428e87e2768e878f0f8e8731c38e7130608e66ee7e8e6481688df0f1508da3f5398d9c36db8d296d798d1dd15d8d14c11b8cf465418ce78f538cd0e5918cafea5b8c5695ee8c44f81c8c305f5e
  | 6, 23 => 0x98bc47b198b9a09e987a51009878d25b98531a699837f69b982aeafe981e4080981a437c97f66a9b97d8addb97c4344e97b096a997a371c297a18fab978fcbc19783c7bf9757acf1975260269750966997454143972145d79716b1ad97109229970c960a96ec568f96bf53e696a2d67c96a08266969ae38d968d98729683b4a596648c299642d91396334bec960b80a8960b250a95d4f211959e892d9578d28c956a02a795464249953cc105953c154d94cc472194c1be1494b3aab194b020449461285e94580ad79433511094322a3f941b85d2940192f093efc79293cd9f949396fc0593824fa7937b3edd93491b5f9337e706932c0ffa93173b5d930355a6
  | 6, 24 => 0x9f5f58909f5dd5099f50e4d89f13157b9f124a239f1172df9f0cddc49f098a4b9ee91bf49ee863539eb86ca49eb561619ea170819e99dd669e8f67d69e7a7c519e6799d99e463c679e4291d29e13164a9dcd98c69dc53b7d9db788b79db708499d89a7b89d7a49429d5a4f729d4bf3ff9d41e0da9d0929dd9cdfe11f9cc58c569ca391ce9ca0402d9c8c6f529c588e859c43ad669c2e52649c2602879befcb299bd872909bb4ab1b9bb3d0d59bafa85c9b5ecd849b503fd59b383dea9b2860219a5d561e9a59b1909a3b2e209a19d55499fb6a8c99c05aac99adf04b99999e86997d9f7d997cc6bd993bdbfd992da2fb992a284c9921a6d798f1d36a98e3564c
  | 6, 25 => 0xa562fc09a55f001aa54079a0a525fb30a50ec826a50886fea4fde125a4fc6b94a4e8d0fba479261ca46ad70ea4680df7a4251743a3f496a4a3f289aba3c7ddfea3b9828ba3a1e031a3817cdaa3650b98a34fdd95a32d7459a2e1b633a2df275aa2ce3168a2cb875da2c4f621a2b11961a29644aaa27e1e97a26a994aa262a5f5a25fa3a0a25d59b5a254e4faa252f922a2514dada231298da22dc980a22239a7a1db5db7a1a77d80a1997a9fa164fb7fa1454acba144b377a1067624a104baa7a0e1d551a0d53b08a08e387ca08716f7a07c35afa0691387a05ed85da05eb50b9ff48b659ff071979fd341cf9f9ebb499f9a13039f8f81d09f79acb89f66b86a
  | 6, 26 => 0xa9e72701a9e05a4aa9acbe1da99b710ca985995fa9506a22a94f44bfa94d20c1a93bbff4a91e73ada91e6979a90c6d67a8e2271ba8dec163a8d827d6a8cd322ca8c42078a8c087aea8af38b8a87d017ca86ed55ea84eabcda82fb4a8a82df9cfa8246ec5a81f03bba807092ba802226fa7f9f41fa7f06669a7e69052a7e004aca7dd279ba7b6aa4fa7b2d957a7b2cc2fa7a7eaf9a79ce918a798fb65a78e95c0a77f607fa775eda3a75eb3a0a742fea4a742c994a726cb25a70465daa6f4b12fa6d4f8cfa6c1d13ba6b6bb62a69f33f1a677c3b4a671209aa640d05ba63f51c7a63e9811a625a067a60c49d5a5d19baca5d11e0ba5c28b0ca5b4c229a5764ce2
  | 6, 27 => 0xb19878c7b194ffe4b15e9897b157e592b139065ab12d6053b129d22db10b5ab5b0f079f8b0d6726db0cb377ab0c3d634b0b0bd70b084cadfb0717212b054b58db038e9dab02e2470b01a4ca9b008ff98b006cc9eb002d1d9afbc90aeaf803354af753242af707731af4e51faaf31af04af19960baf059accaebc3a59aea5a0d2ae8e567cae4f56abae08a91fadfc96a0ade2fa2fadcc422cadb84d63ad88ada9ad6508b7ad42875bace159bfacaa6cb9ac6dc52bac6d3a52ac6d0390ac6680efac63fec3abac75fbab87adabab565f87ab40601fab303c00aafca95aaaedde3aaacb8ff0aaa86008aa9dcc29aa36928faa343d8aaa33d346aa24ccbdaa0f5366
  | 6, 28 => 0xb7b3b732b79760b9b790d9c6b7818fa0b780f8d1b763275fb74dab72b72c53d7b7065085b6cf437bb6ae09a1b67e85eab65e91e5b617019cb61170a5b5f80412b5f5c7c2b5e8b9c8b5e2c0ceb5bbf3bcb5affb01b5a32d31b58372c9b57842fcb5504ffdb545393bb53566ecb504667db4db6cefb4c42e79b4783a4fb46b283eb456dbe7b41bdfa3b405ee3cb3ebbbb7b3d47379b3c47a89b381053cb36b98bbb3522835b34153fdb3395812b331484eb32f8d75b31a485ab301c310b2eaffebb2e81e35b2db53b7b2da921cb2d15bf1b2c7ff8eb2bb820eb2b16c8fb28aa1ccb207fa7fb2073f77b2054513b1f8dcaab1ed5575b1ead7eab1e784d1b1d1db1c
  | 6, 29 => 0xbe79597ebe6997ecbe2f9831be09b4eabdff1addbdbe2cbebdb6cc26bdb4f801bda32203bd983225bd92c046bd8b3859bd629839bd1b982dbccee9c3bccada9cbcca4b56bc9688f7bc81631abc7024fabc676acabc63564ebc54e12cbc4daddcbc2a7f4ebc1caa3abc0693bebbf2f0ffbbf10155bba2f578bb858af9bb7fb67bbb502a77bb395ce5bb11bbb4bb0f72afbadd0adebab27dbbbab02339baa62ab4ba91efa4ba896e2fba2be1b6ba13798bb9ff81bdb9d37fa3b9cddc46b9b34a3fb9ac9224b99cf09cb99bdf84b99ade82b9968efbb98e8086b96ae3dcb92447d6b89531e7b880b8e1b864cac8b8312347b81bf9f3b803f3d9b7ed3871b7db4d7d
  | 6, 30 => 0xc524a216c4e94432c4ba6a74c4abb28fc4993c01c46be923c469f4bcc4577aa2c451ebc4c451e493c4245ab2c41e0c58c40db43fc405e3f5c3e14ac6c3d0ab1ec3bac07ac3a38070c395a59bc3790ddec3646e49c32912cac2e817d0c27f15ccc274224ac251d361c2449abac1e81418c1b5d626c1a38aa1c1a21ea2c192c39ec18dc033c1835c6fc17e9032c15c52bdc13b0927c12d900bc11dcf80c113b940c0baba4dc0b5dda2c0a12162c08a78d1c06f7163c02213c7c01c7639c01a30f8c01a20b0c0067883c005b32cbfcbeb1bbfc20f00bfa6035cbf9e4633bf9be436bf8267b0bf6eea73bf553e28bf4c0df3bee8cf14bec30c54beb7bba7beb4df7f
  | 6, 31 => 0xcb8e3735cb8aac46cb802fd3cb63b748cb3968f0cb2b2db9cb269c0bcb18dc43cb025c17cafd1207caef5cd6caea9644cad88098caa7c88dca5afc2cca52abf7ca4ed952ca4256e5ca3a6bceca10c0f8c9fda218c9e0f250c9c7b516c9c65e70c9c2cb20c9b67325c9ad9785c98c361dc975677cc956dd3ac936b8d6c91a9387c90c7cb5c9061393c8f6e205c8ed28f2c8ec13acc8bcfecec8bc31c7c8baece1c877e7c5c8538927c83c42f8c831c481c80e0e6cc7c5bc2fc7b6a933c7a897b3c79b7cfbc79aa72cc761404bc747bb7ec71c8981c70c771cc6fa8827c67df314c664e11fc66432ecc63860b5c6378679c5e586b0c5c818f4c5820377c5375be9
  | 6, 32 => 0xd159016ad15824d0d14cca72d11a8567d0f93a95d0cc169ed0c88ab8d0aa9e98d0a7fa5ad09b624ed0653955d0331386d03059acd029e6edd02401b1d0234ea9cfdd9938cfdb01bccfd34420cfd2ad51cfcbf3eecfc5b831cfc4bc01cfb18bb1cfa901b3cfa38227cf966cf8cf8097e0cf6bbfd2cf6605d9cf4e9b1ecf371ce3cf2cbd79cf287b6dcf07779bceed20aacea74543ce9f394dce900a5ece8acc57ce535139ce1e91c9cdf908f3cdd35d5ccdb695dacd8f3d05cd6c97cdcd695c6dcd38c51ecd344b3acd2c2020cd1d8617cd19945cccfbb608ccf6b593ccf00397cc84d29acc75139ecc61330dcc59c83acc27e670cbb7007dcb975ab3cb936cce
  | 6, 33 => 0xd8534a6bd8344ba8d829a178d8048efbd7fe89ead7fce579d7d1a5a4d7d09b3dd7c9f8c1d7b7651fd79a81a2d79472c6d792aaead7758a62d76592c4d70d1046d704caf4d6d08b1ad6950074d691816bd6757cced671f4bfd66d75e7d61f1a3dd5d7a2ced5d13d5bd5ccec92d5b9f9add5908825d57dd89ad548632bd50d85c3d50beeb8d4fa7943d4f85ae3d4f07d9cd4895efdd4698a68d44fe58dd446f2c9d431abc3d42b46f5d4201d1ed41f9c8ad401f2c7d3e33b88d377850fd37658d0d36b307fd3551ccdd34339c5d34247f2d3229a7cd32203add31553d3d305287ad2e37ddad2a2a0b3d27d11ded24e7a07d1c02662d18c4d1fd1715c1dd16ada60
  | 6, 34 => 0xdfeda4b3dfd87610dfcddde6dfb55106df8ff24ddf821d39df7ade99df66f12adef1996edec0d8f7deb9f9ffdeb59d76deaad6d8dea1da34de95aa1ade93520ade7b2aa2de772eb3de666465de37874dde02e40fdde67a18ddc4ca0edd9154b5dd53e30ddd1ffc92dd05e924dce77dd3dcd6ff52dcc3a4f2dcb37b25dc943f54dc8e7a96dc81c586dc7e878adc7dd100dc760a04dc4a2e23dc422c3edc056396dbea9b31dbcafc70db9cd32adb71ee7edb5aecaddb55503ddb13ea21db02676bdae48a02da8dabaada246ceeda157a7bd9c4f616d9c0029dd9b0c851d9aee793d987a8f6d98366b8d976e3a4d96ae784d92a3558d925dd9ad908a030d8e8c029
  | 6, 35 => 0xe5dc46ffe5d3b07be5ca819be5bd3e59e5a26fe6e57eaf88e567d70be55468e7e5514195e5237dcee50745d4e50174b2e4f282f6e4eb63c7e4e4698be4d5abeee4d3f2f1e4907816e48cdc77e44402c9e43630d3e42122b1e412ccdde4060cd3e402c21ee3ee4215e3d14d63e39fa026e36eb5c0e349d21de32781ffe325ab6ee30c623ae3024b27e2edd61be2d45d72e26c3903e269044ae21a3f52e20eb7c4e1e622f0e1cf0aebe1a79455e1a48a4fe16d7a84e15aaa74e1489685e122397de116bb79e1089502e0f83345e0ec248ae0e589d6e0bd0580e0a09f80e0830907e07493c2e059f5b9e03284a2e024dcffe01fffcbe0120207e00db7c6dff71dbc
  | 6, 36 => 0xed376bc3ed1de3ffecfb3426ecec7551ece2f8ceecda12fbec92cc0aec79f020ec6a236fec60671fec5186abec47bcf0ec4327faec2e0940ec16e3e1ec1085feebf938b0ebf3701bebc152bdeba23326eb95395feb60e8c7eb4987d9eb385416eb1943d4eb0c8c1eeb06b406eaad2e7dea9c6019ea902df2ea0d2eb2e9fae3e7e9f4e1f2e9e36613e9df7989e9ca96f4e9b3e61fe9a5969de9a3dbc4e99cf978e96583b3e8d692d6e8d55616e8af1290e88eeaf7e868abd4e84a84a4e83b2f9ee8111b1ae7fcf376e7d1680fe7bb4316e7580b59e73aa1c6e73a01ade72fe04ce6d18551e6a1530fe67ee6c5e67b4652e66fe3d7e65eb8bde63235d6e61fe171
  | 6, 37 => 0xf28d5239f28b6661f289baecf2662692f23b9870f230784ef21f72fef2132860f20fcc9df20fc1b2f1f8643bf1e8a254f1c4d2d2f17db80af1710517f16fe0c6f16c2f4cf13d27e6f13b3dadf13a74a9f137e23bf133bb46f10dbaf2f10da847f0cbe5cbf09a22ddf099be39f081ba8ef068d891f05d80aff054e802f03d7a9df02cf8a4f015dc6befdd3853efd72888efcacb4eefbbfc50efbb1891ef9fe294ef96ad97ef4cd18bef4ab762ef42c677ef38fc26ef362d54ef20a52def1032abeef0d9e3eeb81330ee9983a6ee908421ee573519ee3af611ee3358eaee259996ee22fab7ee154bdbee060605edba0509eda83052ed84613eed7a9ed4ed4391ca
  | 6, 38 => 0xf8600dc6f8584b56f85630e0f8246ba4f8055e75f7eebdabf7d0a10cf7bcdf4af780f03df77b6c51f77033caf76bd6d6f7687644f73d0b7af717e83af7151687f7071100f6f65b19f6e9dcbbf6dc3d9df6c3666cf6b5507af68c4563f686436ef67fadd4f67c7ce3f67ac6d2f65e095df655f61bf6462c66f644b714f62828bdf609668af60924e5f5e713aef5b68557f5a3bbe0f5a02696f53d8cc4f535d4def51bd128f51082ecf4c13847f491a599f4908943f489cb05f47b0400f4739491f46c8221f466fa6bf43243c9f414322bf4073968f3caac54f3bc1a1cf3801733f3536250f338b215f3069ea7f2cb78d8f2c3a399f2bc8680f2bac098f2b40e1d
  | 6, 39 => 0xfe66fc6bfe60640dfe44338bfe1b676efdef90b8fdc7c103fd9f3052fd90d7d0fd90d141fd4970c0fd458beafd3fd761fd2eac1efd1e2e4dfd19c6fefd187cf4fcf6ad1afce8d9b7fcc384a7fc95b749fc4bc64afc376dc2fc2b0dabfc09a917fbe7c49afbd848e7fbab1b50fba9c0e5fb9b8740fb6ff64ffb6a01fafb5d9281fb5d4ea8fb03fd2ffadeaafcfad97269fad63968fa9d9133fa910662fa82850bfa81c0b7fa706788fa6a6548fa35fe19fa3008b4f9fc6be8f9fa532cf9ec8f44f9e52b5cf9d9e059f9d2e8e6f9940a4ef99168d0f9777f19f9386295f9325f91f9313225f8fc8db7f8f40f06f8e4b083f893db15f889a2c8f887190cf881c38e
  | 6, 40 => 0xffff9b07ffe50da5ffe3fa89ffdef60bffd73bafffbba740ffb6ba41ffa89875ff923523ff8ee1d6ff64fa8aff401c19fef91c0dfeeae981fedab076fed2eb3bfec2dfb9fead6d16
  | 7, 0 => 0x2583c69924daf21d2429127222f48f8c2200a8ef21c99be521a8620b20bc0fdd202fbf561f7d4f3f1f436d281f2790551f16380d1ea802361e50a10f1e3bac671b8aa26a1b4f0df71b25f3a91b0173181a79258e19ef57cd19b88af7199f5f93184e1a8e17aab85b1701e541162a946a1600da76151f252714e17f6b1495c97613c78a9612d00b3f119c9bfc116b7904105d54731058cbbe0fec26080f837eb50eeeef0e0e7383530d59fc0a0d0dfe170c74e5bb0b9f98b20afc43060ae593d50aa4161f0a26f5fd0a03e2b509e2bbbd0974d4bb090d6eb408088c3707c232ef079b5dee078efde606257e5f055409fa045f366803732ac503254368019d2ee6
  | 7, 1 => 0x532816c4522a38b651db392850ce08e54e0ae47e4c6898454c67d2ee4bb75dea4acb0bbc4975830c47bdfd5c472264c644e04f8d43e767d243e318934318489242b0cbf64298ab7f428d035441cff51341690f40415bb2804093c2374043c9fd3fdbc0b63b26db903b1e5a1b3845e13f361f6a7a357eca0434b0cb8f34a05d4034868e873467e4ca3414ebf1341309da33c4796132d3405c32a2f01d327a6bcf3216e1eb315e8b562fe39c9c2f96325f2f36eac22ec78b8f2d4ee8da2c3561912b00d0ed2a4d93002982f0a92941749e292bcfa329014be2281e720c2815f0972780884f26a5cf57269d4de2266c889d2649ec73264668cd2610100d258c480e
  | 7, 2 => 0x7ab5bcec7aa2b5877aa1ce3779cc812e799176c178b3a66d7891b3b8770f4e3f764585d575ff193a73ba35cf71e0cf4a70b86cf870682c95704feb476f89a1c16f367d346e1e5c2d6d6ab4c46d5a53076bf2120f6be726d86be43cfb6add4a646ad94e7569f3747769676b8f6894e69f65894a34656abff2655ea32164ecb13864d14571648bc13a6432baff6410a77f63f4caac63bbb514636bbcda625700df620c88e1620ace08618cfab1612065035f84236f5f247df25ef517795e5072d55d129b915d0a1a1c5c34cd135c2e13b05c2e03685b4f406c5ab570fb5aa47af958debd545876b19f57aad7145767f31d57661a9f569c8b9055b03962545eb2a0
  | 7, 3 => 0x9eb86ca49eb2691b9e973ce39dcd98c69cf4740b9ce146989befcb299bd674b99b6916489b291c169a7d73b99a610ae799dba3bb992a6f0b989ce8d798630106964b5a889642d913959813a09546424994f8933b94c2c69793cd9f9493b7475f9398e02493788b2f9241ef5391223d3590b3b74b8fd54a878f9570a78efce0908ee8f8598dd2e6d98c9e72d38c58e9438c461a4b8c115cc3894af97988a81302889a1c76886ab2df87cc21bc87c4cf6d8734170386981ddb863508a885947f5384e938ce82dce69481f029b780c5dacf80778702802ccc167f482aa17f2d989a7f162ddf7e71ad8b7e190e847d5c793d7d2e058d7cfbddfb7bec58c87b72526d
  | 7, 4 => 0xc4821a33c41b66cbc33ee7e2c2f4f898c228986bc0a4267ec0662372bffc0f12bfe4b3a3bfced975bec2c28cbdd900b0bdd07f3bbd32e713bd299b96bce62531bc20aa84baa807cfb9bba6c6b98e8086b8e659bdb799c159b762f0afb6e4533cb6ae09a1b6769e81b64ae254b6166fd6b5e349fcb53566ecb366aacdb2b1ba1eb1419ff1af753242af69b01eaf59c7e4aef8a561ae64744fadd8816dad5db9eeace40d3fabe51739aaecc24aaacb8ff0aa9dcc29aa213212a9df3dc2a9d1b302a99b710ca8a88f5da84eabcda7d24483a6f26c63a6d4f8cfa5a6b4aca45b0436a443a8c7a43b2752a2ce3168a2514dada22f745fa15a27569fcc52739f9ebb49
  | 7, 5 => 0xeeac7819ee994bf8ee060605ed2257f0ecace8f6eba9b53beba23326ea902df2e88e01bae84a84a4e631ca24e5c07ab4e4fb2e48e4b9276fe4063d6fe3828b93e2f6cc52e2b34df8e251e373e1ae80efe17cb21ce00db7c6df155b97de17f42adc6c9a6ddc4db2cfdc45315adc0e4c9adbb99604d97bde48d951a140d946d8ecd8f0e129d8534a6bd5d7a2ced5653317d55cb1a2d503f40fd4eb50a0d4876499d4201d1ed3b632b0d33acc35d100744acfb7b15bcf291408ceef2316cecfcd40ce8d4acece52c4face02d0e8cd2be1a2cc603af1cba2ea2cca5afc2cca3a6bcec9c2cb20c9b67325c70ba5d0c6adaa0ac67374c4c522e6d0c4fad20fc4ba6a74
  | 7, 6 => 0xffae031bfe156072fde5dfd5fb679e49fb5f741cfb43d8d8fb17a60ffa8b0680f9818a2df96e2178f93a33a8f8267fbaf80397ccf7eebdabf760da4af414f67ff3dbecc8f3d9f264f33668d9f2c3a399f1e8a254f12017d5f114d409f1063df3f01d1233efd72888ef882dce
  | 8, 0 => 0xd5d7a2ceceef2316b762f0af9dcd98c68fd54a87569c8b9034b0cb8f21a8620b202fbf56
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1000a204001400e20600410c9204000180a20600048c020400214c420600000000080032406204000080a2060000000004003140620400214062040030040204002148420600048c420600104c4206003100e2040031006206003000a20400314c4206000000000500314c0204000000000200000000070000000001950400630400000c51050000000003001400a20400140c020400404c42060000000000
  | 1 => 0x3400620400314c4204000080e2040010406204002140a2040031002204000180a2040034041204002100e204001040220400324c020400204c02040031002206002140220400210c02040000000006003140e204000080a204003100a20600014c4206003408520600204c420600344062060030006204001000e204000400e204003240e204003440220400104402040014402204002140e2040021484204
  | 2 => 0x180e2040024440204002000620400324c8206002400e20400310c0204002048020400304c020400324022040031402204002100220400000c4106003240a20400410c920600008062060030002204001440e20400144c0204000080620400410c12040042041206003100a204000180e2060034049206000000e10400048c42040002802206000280e2060034081204000400620400104c0204000280e204
  | 3 => 0xd424406304001400a2060000081102001040e20400214c02040020406204002440e20400304c42060020402204002400620400240022040034041206001040a2040041081204003448420600000c010400048402040014480204000488520400244c02040000002104001400e204003400a2060001802206000080e206003408520400100c0204000000610600244c420400324c8204003140a20400244c4206
  | 4 => 0xc11060000040104000008410400000851040000080104000000a106003140e20600000c510600000c910600000c410400000c910400140022040024041206000400a2060002806206000440e20400340062060024406206001244820600414c8204002040a204004008520400120c4206003108420600324c42060032006204000000610400420c1206002040e204003400220400244022040010002204
  | 5 => 0x1440a2060032402206003040620400320c4206003040a2060010406206002440e206003100e206003440a2060024406204003200a206000000410600310062040021002206000004910600324062060000084106002040e20600000851060000081104002140e20600000c110400000811060010006204000000e106000000210600000c8106000004110600000c8104000004110400000c5104000000a104
  | 6 => 0x324c1206003000e204000440a206003040a2040000008106002100e2060004406204002040a206002140a206003140a20600240062060021006206000440e206003040e2040004406206003040e206003240a206002400e206003200e20600240c42060000048106003040220400304062060021402206002100a20600000c0106003404020400048c920600320062060031402206001040e2060034406204
  | 7 => 0x1040a206002040620600214062060032002206003240e2060031406206001440e206
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2040407000b0402000a09000802060402050207040605020200040300020100
  | 4, 1 => 0x90000
  | 5, 0 => 0x1e04161b16001d1c1b041a16191817041615140b13120b11100f07090e0d0c0b
  | 5, 1 => 0x23242b2a230a280429280d22022628270b0426230925241602232221201f0704
  | 5, 2 => 0x42f2e1600040408290c041e1f1e282904262d1916020206090416091904162c
  | 5, 3 => 0xb3c05023b3a3938330237093626353433000408320b31192e1630100730092d
  | 5, 4 => 0x3d0842280e07042641092d0b400b3e2e34043f02113e0b16321200153d240b04
  | 5, 5 => 0x9301e3d33044b004a13233316420909494804043a00094730460b45190b4443
  | 5, 6 => 0xa0a113404110d020844421b09264e390e081609164304073f0a4d4c3d1e292d
  | 5, 7 => 0x26332d232d090421015453192d52003e0b5100334007040e0b0850464e294f4d
  | 5, 8 => 0x228422607211f2013384e5a0e190b040d2b590b58570b3c0d08280756552738
  | 5, 9 => 0x102033265a301b5004082304040b4d27160d1e1b5029492958395c4b005b263c
  | 5, 10 => 0x30040441074208330b1c1e5a605f385f235f16584a11045e161e29095d5a4217
  | 5, 11 => 0x526523160d044f4f2b431041566416632c1b5f3811101662501b16615e290900
  | 5, 12 => 0x3429041b385f2d0c4d0b1604256849672d4309301e37045013023f040466045f
  | 5, 13 => 0x6c015f49086b0438040e003f091d080d086a0e24690d3a2e22220958005f0404
  | 5, 14 => 0x382d0409280b593e2d303a13723f437104091170046f0d09496e240b2e09046d
  | 5, 15 => 0xe04221b0d032d09261e0e4204243a5c0e0b380472610404080e1f004407430d
  | 5, 16 => 0x2e602d3041046f02041034365022041e281359041d22162f380b092724730067
  | 5, 17 => 0x2204243e76095f047538280404047467440907334a50042213417204304a241c
  | 5, 18 => 0x3009785c5c4024230e3d50603d504c1e0c4d08291634392c77160f041407073e
  | 5, 19 => 0x433d7a045009307904043e625404502d4d073e240f3d650d11006508042c2419
  | 5, 20 => 0x42b1c500b65343d7e04695a7d6b7c1304042d194000457b0f4f0443090c0461
  | 5, 21 => 0x27004f1f40697f070b65700d5a087c087000260d00583d297b04430b070b3d04
  | 5, 22 => 0x2d04040451430434828104440c3e070450803d28020b28042804472604650700
  | 5, 23 => 0xd3349160920098523402d0e3e2d1e66845012095834040e4f04288333094f26
  | 5, 24 => 0xe2885804e3f2616341b5a16238764861b0284581b84735816300074422842
  | 5, 25 => 0x404385850001d043804580e0958501634023e3e5f1b2b23040b0b5042281008
  | 5, 26 => 0x515804803a0409028538807b891b5858324a3e0b30444a40110988448029383b
  | 5, 27 => 0x380b231b130409393e134a354c2d09084d047b4d74270e080d341e0b8a041b
  | 5, 28 => 0x908731c00040623040b0208778c3316840c19000b1f4d045e09513e381c168b
  | 5, 29 => 0x6f1f4c0408044d0b3a69280d3338664d30278e386530114322290009002e688d
  | 5, 30 => 0x720033390434890d2b27010416283e08220959040200160423724309870b1231
  | 5, 31 => 0x50043258160b8a5f85045f163b0e041527380f8f16408a7f400b500439210404
  | 5, 32 => 0x4440504264404294f43836734225f345f6734441e465062915090800804570d
  | 5, 33 => 0xb3319290d0f4374624904040b0d0c00401e340b080929247240636724341692
  | 5, 34 => 0x9394340f09550c0416654e22690b43652263580b1b240a6d933a330c7b5f091d
  | 5, 35 => 0x162458300924096c2e0e1702160504286007166d7b1d0407
  | 6, 0 => 0x46b5404040b6b980b090b0b64124747000416160b969796097047440b95240b
  | 6, 1 => 0xa0090417099f9e7030249a09099d9c5400049b001c9a996d80015f300b119524
  | 6, 2 => 0x54129a049e70309b9aa0a104432ba30454a2a16970709e510b42081916097096
  | 6, 3 => 0x54a90408a86b405474950470a74795a6040b09a5950b9a677e54a416166b7009
  | 6, 4 => 0x4708554049a509d0b9b962b9a040454094d0729a1709a47a73faa0716161930
  | 6, 5 => 0x853007260e2e0000040930544d9e294709045407169e04649516a20b0416649a
  | 6, 6 => 0x8096404709e0b9c1047043304163009549b30220404a6471909ab6b2f045170
  | 6, 7 => 0x9b9d04690419090716249a161909a1089e4064a49eac30040da7108530a19a36
  | 6, 8 => 0x4040404a516330b0b0bae160795479b30296b074728ad0e5470040813082630
  | 6, 9 => 0xb0400043e2209541607303085644764a70b5400090049541609070447852696
  | 6, 10 => 0x3000708507b06b0407af04470b04049aac1634a447a109101614160b089d0870
  | 6, 11 => 0xa754972704540b30041647b1540b9a9e07470b54476447706b0b509e52980854
  | 6, 12 => 0x704083d0900672d09a430161e249a1039263017850404475416070464703944
  | 6, 13 => 0x540b09161619166b9a09476464a109af306bb397309e9e2db23d700430090404
  | 6, 14 => 0x1609196b077a64a75454003030a09a9e9747b670790409b5706bb44700700400
  | 6, 15 => 0x9a04085458af09b7166b30079e0404849698090496640700a1a03e041639300b
  | 6, 16 => 0x46b70049eb804300b43047096169a1170a7045f9c6b6419470454a7040b0904
  | 6, 17 => 0x80754097c300470a004a7169c0b240b0800160430547b0030044330040419b9
  | 6, 18 => 0x300454082904850b4f0924a608546b9a3fa76b089a70549ea09e04a0ba045a51
  | 6, 19 => 0x97004165c4d700b9c0085099e800d9a3da007ad08049e9a1904850d09a0169e
  | 6, 20 => 0x6470549ca7265404081e70540464700454bb16a749090429a57051a581a6300b
  | 6, 21 => 0x70a6a054006600aabd24854734aa099a966b9e080bbc0b040896046419281670
  | 6, 22 => 0x5854640b9c09856b049e9c700000af0460a030be040bad709eaf0b298508703e
  | 6, 23 => 0x16ac16ad1e0816236470a0610baa0058541630309eaa649e9e64960b4309090b
  | 6, 24 => 0x856b049c04a46f1600169ea7856b0b30090847a670850b96000785543085001c
  | 6, 25 => 0x1409a20b0b30a20485a116046b1b30701664859a6409850444080b471b700b00
  | 6, 26 => 0x7040546bbfaa64042304aa509e0070a054b6476047048516aca6a754049a64a0
  | 6, 27 => 0x7af0b0430089704309d16300b090404ac1100859616047830a623049a9547a7
  | 6, 28 => 0xaa0470a2aa670447092d04383254309a1e045f471c1600160400a0166b3e09c0
  | 6, 29 => 0x95885859bac85851f9e963a7097000096540ba08538a6859c0b300b160b58c1
  | 6, 30 => 0x850b1e00a1af5f2e4930477b041696271654ac30643400090870168a19aa0404
  | 6, 31 => 0x190e080004161b0ba70b9bad5485089a099a049604170ea1852e0467a6042d9a
  | 6, 32 => 0x70c3089709041904099c54a5094d5ea254c230707016a7b895641616040970a7
  | 6, 33 => 0x9596399c04c4a7049e479c3d049fa500049aa72330a7120977070d981685700b
  | 6, 34 => 0x416448564c6a90419040700046aa69a16c56470a10b0ba7541695160bb3a70b
  | 6, 35 => 0xafad7000700bb69e04a0a29d9c3004548e855c04c785a60e0b73040b04389f0b
  | 6, 36 => 0xa164380816542458040970046bafa7975497a6309c9a0b707009709e4770a704
  | 6, 37 => 0x9af8f1630160b700b16040970746b1685a05ca2301654708564476bc8169e16
  | 6, 38 => 0x45404a0042109040b0ba2001b0b300704089b9c870947c90b300404047084a1
  | 6, 39 => 0x16cba204960ca708c67070939e9509ca096b040f1c640b543030706b090b0450
  | 6, 40 => 0x320900704d9a4096a9072916002d0816086b09044085a0a7165a7019a7047030
  | 6, 41 => 0x16166b6b0430117008193088700470641ca00419096b0b09090b9f0996a07070
  | 6, 42 => 0x83a1ce646bac49cd160407166b0b16855f170904a0ac70042864a704cc6bac30
  | 6, 43 => 0x709eac0934a00470cf0408540b0bb9a5123404096b961904004f906016041654
  | 6, 44 => 0x9c04040b16af096b9ca2702985046ba70704ac0b4770a3a0a2a704549a070b30
  | 6, 45 => 0x640498220e16041616004709243d07040496300b9a1608a024169a162b0b0416
  | 6, 46 => 0xcb1654ac70396b00336b1f98049e47a996040b0b5430966ba3a2049e07a1005c
  | 6, 47 => 0x6b0b163d0ba0476b0450479870700c9a70a316090416079e6b08a0a70004a597
  | 6, 48 => 0x9330847960baa7064096b002430646c96d06b0708300ea1a9090904646b09a2
  | 6, 49 => 0x300ba204168593d2a7478534d11e9644294709a79ba319a270aaa1a543003098
  | 6, 50 => 0x4770166ba0d3090004299c549e308716160916160451090904186b302e047067
  | 6, 51 => 0x449abe852409161c9c85a016192143a100043aa79e1d199e1630a09409641954
  | 6, 52 => 0x4169e6b1604300816041908009e950b540b4c9e85496b040b0430a709076b04
  | 6, 53 => 0x47070ba7d5841907167009a416091947966b30a6106b0404d4049c95a385a085
  | 6, 54 => 0x640416a1a5190454a65454309d54162830260d9ca0478428309630072426a7d6
  | 6, 55 => 0xad3909300b040930470b9a094785a147840b19a7709654a097a06496980b6b96
  | 6, 56 => 0x4a730aa0b4a079f96499aa70b090429049d161270afa6199c9d9c0704546b00
  | 6, 57 => 0x9a00a5856485169e4747478530ac0b85ac549734a635a370090947646b707028
  | 6, 58 => 0xb0b549ca58507a1a7477008302985d79e081504a016300b040b2bcb24095830
  | 6, 59 => 0xa50b1b9574040908700470303947078596a470a204ac0430702d0902a3470404
  | 6, 60 => 0x408a40b4747d8a1850054543e0409859e3d51640c04a2309a28500954850426
  | 6, 61 => 0x930fa0a942b03023ada700a64704095f0404162304479c700085423e30d90770
  | 6, 62 => 0x38a60704540407090704161616080c470404160d47302954044416700c640b0b
  | 6, 63 => 0x160b4309a804003f040864af160985a69e09649a040716049e4796da47164747
  | 6, 64 => 0x400042e09a016094d1711080b041b0b2b70a6690708040404005c6411540804
  | 6, 65 => 0x30009c0970728508643070009e16473e083085644d09a2099fa20470ac1a0a0b
  | 6, 66 => 0x3097003edb040b04000b165454a6094709040b6485640d70080804544e971204
  | 6, 67 => 0x9a966b70040b094d19ad0470490bdd162b2a049f282370003096701647dc0400
  | 6, 68 => 0x404704716005438640016a909a7850b09162da0197019099ade04aa300857a7
  | 6, 69 => 0x98aa70846b1c58acdf9a9e04a79630b4496409195408096b3c0470049a3d0909
  | 6, 70 => 0x5416074d16098554160470a0672d7d16e06b6b139ede1ea06ba9191609a2700b
  | 6, 71 => 0x6be2041b335016749a1c30000b5400980004309654440450087033040700e109
  | 6, 72 => 0x5464854016a7546b0496700be30796160b970796547030a7a61609700004a70b
  | 6, 73 => 0x9aa00400ad300b93044664000416a585049630a70b82099e1604232e3030aacf
  | 6, 74 => 0x4546b549c045f10ada61b960909746b28960b161616e208700454a67008a0a0
  | 6, 75 => 0x204540404859a0016a763850b041030307096a7975f5c0464386b54700b40a4
  | 6, 76 => 0xb749ea0003016070454304770a74f5404160085046b30a4309a41e430850956
  | 6, 77 => 0xa20885300b3008049ea2099aa604306b0ca7a75ca030090bb9a32e04db935496
  | 6, 78 => 0x4540b090e70961685259ae5089f95af0b346b0447965f6b300ba26b04045016
  | 6, 79 => 0x91671080ca204a0071104a093475404543d19960b7098960b0916300b966b4a
  | 6, 80 => 0x6b966ba7549509e670a00b1747549d160054
  | 7, 0 => 0x16a708649a3016309c16169a169c1664099c16169a30a20470a19a30076b1630
  | 7, 1 => 0x164704161616167016167054169c4764951698a216a5a709a16b1616ad301630
  | 7, 2 => 0x306b169870a7160b163016a2641616166b1630070908ac1604ac16090b975430
  | 7, 3 => 0x96301630ad47a61670646bada404309504af641630073007a1ac169f649e169e
  | 7, 4 => 0x19161647a7a900980b0b30a530080997303030859ea0853085a70497853054aa
  | 7, 5 => 0x96af169c043047a03016af7004709f308508161616859aa730169f9a4716040b
  | 7, 6 => 0x709a041916a41609300416300930161670a06b086b161630160416093016aa16
  | 7, 7 => 0x85540430165470048504a798a2a516a2ac16306b6b306ba9a698a59a16161604
  | 7, 8 => 0x309707160b000795a295a93030a10809a7a16b160454161630301630169c9f30
  | 7, 9 => 0x16a4040404309516303000ac16a4a1301616301630301664477000a50047a430
  | 7, 10 => 0x169a3030309a5430164730009c1630adaa30544707a685649e4785169e309ea6
  | 7, 11 => 0x88554a009a0a7300796aa1696aa1696a90430a70b709730163030a90b9eaf97
  | 7, 12 => 0x166419af0b4709ac3000aa169630ad161930963085959f306b5400
  | 8, 0 => 0x303016301630161616
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 1 => checkCutEntry dom_19 roots_19 4 s ws hint
  | 2 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 3 => checkCutEntry dom_13 roots_13 4 s ws hint
  | 4 => checkCutEntry dom_30 roots_30 7 s ws hint
  | 5 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 6 => checkCutEntry dom_23 roots_23 7 s ws hint
  | 7 => checkCutEntry dom_7 roots_7 4 s ws hint
  | 8 => checkCutEntry dom_22 roots_22 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 61 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 61 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 528 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_544 : ∀ i, 544 ≤ i → i < 560 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_560 : ∀ i, 560 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_576 : ∀ i, 576 ≤ i → i < 592 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_592 : ∀ i, 592 ≤ i → i < 608 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_608 : ∀ i, 608 ≤ i → i < 624 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_624 : ∀ i, 624 ≤ i → i < 640 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_640 : ∀ i, 640 ≤ i → i < 656 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_656 : ∀ i, 656 ≤ i → i < 668 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 656 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 668 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144)))) (range_split (range_split (range_split z5_160 z5_176) (range_split z5_192 (range_split z5_208 z5_224))) (range_split (range_split z5_240 (range_split z5_256 z5_272)) (range_split z5_288 (range_split z5_304 z5_320))))) (range_split (range_split (range_split (range_split z5_336 z5_352) (range_split z5_368 (range_split z5_384 z5_400))) (range_split (range_split z5_416 z5_432) (range_split z5_448 (range_split z5_464 z5_480)))) (range_split (range_split (range_split z5_496 z5_512) (range_split z5_528 (range_split z5_544 z5_560))) (range_split (range_split z5_576 (range_split z5_592 z5_608)) (range_split z5_624 (range_split z5_640 z5_656))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1301 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 1296 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1301 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 z6_256) (range_split z6_272 (range_split z6_288 z6_304))))) (range_split (range_split (range_split (range_split z6_320 z6_336) (range_split z6_352 (range_split z6_368 z6_384))) (range_split (range_split z6_400 z6_416) (range_split z6_432 (range_split z6_448 z6_464)))) (range_split (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544))) (range_split (range_split z6_560 (range_split z6_576 z6_592)) (range_split z6_608 (range_split z6_624 z6_640)))))) (range_split (range_split (range_split (range_split (range_split z6_656 z6_672) (range_split z6_688 (range_split z6_704 z6_720))) (range_split (range_split z6_736 z6_752) (range_split z6_768 (range_split z6_784 z6_800)))) (range_split (range_split (range_split z6_816 z6_832) (range_split z6_848 (range_split z6_864 z6_880))) (range_split (range_split z6_896 z6_912) (range_split z6_928 (range_split z6_944 z6_960))))) (range_split (range_split (range_split (range_split z6_976 z6_992) (range_split z6_1008 (range_split z6_1024 z6_1040))) (range_split (range_split z6_1056 z6_1072) (range_split z6_1088 (range_split z6_1104 z6_1120)))) (range_split (range_split (range_split z6_1136 z6_1152) (range_split z6_1168 (range_split z6_1184 z6_1200))) (range_split (range_split z6_1216 (range_split z6_1232 z6_1248)) (range_split z6_1264 (range_split z6_1280 z6_1296)))))))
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
private theorem z8_16 : ∀ i, 16 ≤ i → i < 24 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 24 → Z 8 i = true := (range_split z8_0 z8_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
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

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 10 := S_31.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffffffff00000000, 18, 50)] (by decide +kernel) (by decide +kernel) low_31

def target (x : Fin 6 → Bool) : Bool := (17057841749683970225 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 0]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [0, 2]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [13, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_129968__k11_aux

theorem PEqualNP.Outside.V_meta_129968__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17057841749683970225 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17057841749683970225 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129968__k11_aux.upper, PEqualNP.Outside.V_meta_129968__k11_aux.lower⟩
