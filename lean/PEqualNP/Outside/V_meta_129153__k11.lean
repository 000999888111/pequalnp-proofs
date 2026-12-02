import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129153__k11_aux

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

def dom_38 : Nat := 0x5500000055
def goal_38 : Nat := 0xc0c0c0c00f0f0f0fc0c0c0c00f0f0f0fc0c0c0c00f0f0f0fc0c0c0c00f0f0f0f
def roots_38 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xc8c8c8c80f0f0f0fc8c8c8c80f0f0f0fc8c8c8c80f0f0f0fc8c8c8c80f0f0f0f
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xff0f0f0f00000000ff0f0f0f00000000ff0f0f0f00000000ff0f0f0f
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xc0c0c0c0cfcf0f0fc0c0c0c0cfcf0f0fc0c0c0c0cfcf0f0fc0c0c0c0cfcf0f0f
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xc8c8c8c8cfcf0f0fc8c8c8c8cfcf0f0fc8c8c8c8cfcf0f0fc8c8c8c8cfcf0f0f
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xaa000000ff0f0f0faa000000ff0f0f0faa000000ff0f0f0faa000000ff0f0f0f
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xc0c0c0ffcf0f0f00c0c0c0ffcf0f0f00c0c0c0ffcf0f0f00c0c0c0ffcf0f0f
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xaac8c8c8ffcf0f0faac8c8c8ffcf0f0faac8c8c8ffcf0f0faac8c8c8ffcf0f0f
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_38
def pairsG : List (Nat × Nat) := [(4, 0), (32, 0), (6, 2), (34, 2), (6, 38), (34, 38), (36, 38)]
def r1sG : List Nat := [4, 32, 6, 34, 6, 34, 36]
def r2sG : List Nat := [0, 0, 2, 2, 38, 38, 38]
def mpG : Nat := 0x7f
def pool6G : List Nat := [6622940233728]
def xsM : List Nat := roots_38.map (· &&& dom_38)
def goalM : Nat := goal_38 &&& dom_38
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xbea12614834a950169ecf1220aa7cb22
  | 4, 0 => 0x69ecf122
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x20000000201100000011a0000000a154000000022000000220500000005
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x4e9a70d326883
  | 4, 0, 0 => 0x993
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 39 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa43aba9e2a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3803e1c3e0f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_38 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_38 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_38 == dom_38) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_38 goalM u ys) : RunD dom_38 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_38 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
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
  scr dom_38 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_38 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_38 roots_38 goal_38 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_38 goal_38 := by
    have h0 : isConstB dom_38 goal_38 = false := by decide +kernel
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

end S_38

theorem low_38 : Lower dom_38 roots_38 goal_38 5 := S_38.noCircuit

theorem low_39 : Lower dom_39 roots_39 goal_39 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa, 34, 35)] (by decide +kernel) (by decide +kernel) low_38

namespace S_60
def pairsG : List (Nat × Nat) := [(4, 0), (32, 0), (12, 8), (40, 8), (12, 28), (20, 16), (48, 16), (20, 28), (56, 24), (60, 28)]
def r1sG : List Nat := [4, 32, 12, 40, 12, 20, 48, 20, 56, 60]
def r2sG : List Nat := [0, 0, 8, 8, 28, 16, 16, 28, 24, 28]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [66229402337280]
def xsM : List Nat := roots_60.map (· &&& dom_60)
def goalM : Nat := goal_60 &&& dom_60
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x33605d95
  | 4, 0 => 0x729331ec
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x11110000111100008800880088008804444444400000002200000022000001010101010101010
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 61 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e0c734ac02b5
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3f0e7000e4290
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_60 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_60 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_60 == dom_60) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_60 goalM u ys) : RunD dom_60 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_60 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_60 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_60 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_60 roots_60 goal_60 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_60 goal_60 := by
    have h0 : isConstB dom_60 goal_60 = false := by decide +kernel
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

end S_60

theorem low_60 : Lower dom_60 roots_60 goal_60 5 := S_60.noCircuit

def isoMv_54 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_54 : Lower dom_54 roots_54 goal_54 6 :=
  lower_iso isoMv_54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39

theorem low_55 : Lower dom_55 roots_55 goal_55 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa, 34, 35)] (by decide +kernel) (by decide +kernel) low_54

namespace S_61
def pairsG : List (Nat × Nat) := [(4, 0), (32, 0), (5, 1), (33, 1), (12, 8), (40, 8), (13, 9), (41, 9), (12, 28), (13, 29), (20, 16), (48, 16), (21, 17), (49, 17), (20, 28), (21, 29), (56, 24), (60, 28), (41, 57), (45, 61), (49, 57), (53, 61), (56, 57), (60, 61)]
def r1sG : List Nat := [4, 32, 5, 33, 12, 40, 13, 41, 12, 13, 20, 48, 21, 49, 20, 21, 56, 60, 41, 45, 49, 53, 56, 60]
def r2sG : List Nat := [0, 0, 1, 1, 8, 8, 9, 9, 28, 29, 16, 16, 17, 17, 28, 29, 24, 28, 57, 61, 57, 61, 57, 61]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [14552040800284]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 5
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf7c75f30e4a8ba1dc0d34a599be32b2462ced136
  | 5, 0 => 0xe4cf753be335c3d39c6afba4782e51cd30ead9671c4a1dc1
  | 6, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c0033333300333333ccc0c0c0ccc0c0c3333333330303030cccccccc000000033000000330000008888888888888888303030303030303
  | 0, 1 => 0xcc00cc00cc00cf333000033330000cc00cc00cc00cc00000000033333333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2718437164352144321432104
  | 5, 0, 0 => 0x327143a9105392715a971853a71b543a915
  | 6, 0, 0 => 0x3a9715
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xaad7553cffffebd755ffffffff28aac300003cb2cc5528aa
  | 0, 1 => 0x30fc0ff3fc00cf03f000d755
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaac300003cffffc300fec300fc0000ffc300fcb2cc553cff
  | 0, 1 => 0x3c0fffff00ffc3f003ffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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
  | 4 => 4
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x93e9251582db6a4a635ae4950e7e845c
  | 5, 0 => 0xe3c1d732653667d8145017b203425ce7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x84100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0xf
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_60 roots_60 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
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

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 7 := S_61.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(4, 0), (32, 0), (6, 2), (34, 2), (6, 22), (6, 38), (12, 8), (40, 8), (14, 10), (42, 10), (12, 28), (14, 30), (14, 46), (20, 16), (48, 16), (50, 18), (20, 22), (20, 28), (56, 24), (58, 26), (60, 28), (62, 30), (34, 38), (36, 38), (42, 46), (44, 46), (62, 46), (50, 54), (52, 54), (62, 54)]
def r1sG : List Nat := [4, 32, 6, 34, 6, 6, 12, 40, 14, 42, 12, 14, 14, 20, 48, 50, 20, 20, 56, 58, 60, 62, 34, 36, 42, 44, 62, 50, 52, 62]
def r2sG : List Nat := [0, 0, 2, 2, 22, 38, 8, 8, 10, 10, 28, 30, 46, 16, 16, 18, 22, 28, 24, 26, 28, 30, 38, 38, 46, 46, 46, 54, 54, 54]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [68437049081856]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 3 => 1
  | 4 => 24
  | 5 => 247
  | 6 => 232
  | 7 => 25
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdf023bf9
  | 4, 0 => 0xfbc7d744e547489be2d1b75cdfa2e0b8dead96cbc668c2b7bfb6ecf3a353fbaa7e23df686eef07d8571502d35650a57853063fff5117a7a74de8d10343a337843bbcb35534dec975319337572c5154841e1345111ae46e6d0400409d00d169f9
  | 5, 0 => 0x3cc248c53bd04dac3b0dd7453a6cc6bd39bb3867397f032a3864d23736e6dd0634e58cba341aa4e432be0a45324edf1b30f7ff4730abf9e22c1a350c2b09be4229f7456d29c9d90e29c73b302942567f287c13642837a42527cbf7972787a03e2783d48b268bb9fe25946df92423e66522a36a8420f7805d2059c2491fdcef291f7ab4001f216cd71d6940e71cf4aad71c4bdd5c1a3a08f219df4e0419c0f4141926451818044fc9179aca1f15b3981f149634941407adf8139a4e540f9fb8430f6688ee0ea3c7480e0614b30ddd98cf0d2698010b7aadda0b039c260a582c2d0957b1ff091b452108cbeb1608af7be7062a1e55043745d9038ba2ac01601b12
  | 5, 1 => 0x6eef07d86dcb8d7f6c73d81e6c398cfc6c0b5c116ac8e4b768a13c2868a0cdff67cea8fa6597d511650b66c364cdbcf862c562406241e0d46210ae1e615b6018611079bd60d5fbae5f65741a5f5c7a9f5f5c2f6c5efef69c5df0d2065db045455d3a2cd05cd684815aea7fe15a38622259773df05815664757cb001857c3d0e856d5bb6256be689155a85e485520dbb955127e6a5456f3c753b32f76531be147522688885172f333514bd80350026b9f4c68a5f34b465c2a4af8624f4abed99b4a70dfc048b7fab548b25dcc479a972a4772b2e7476948044719ce5f470c108e46c2f73a45526fa644489535422112c041b1e796402cd6d73d6713523cd1cc4f
  | 5, 2 => 0xc01107eebea9c8f6bd197007bccf93f1bc6ae1d8bb3172ceba98ddb9ba5e7585b6c6126bb6781890b61c4114b5b8a332b448b408b220c45ab074da33ac6df98dac259c9bab083910aa79b274a92b7524a710d96aa3d032b2a27d3342a1821a64a12ea00c9f3def929cd978ea9bbfe7989baed36a9a02e94399d58603978846ca963432e2962bac2b95c9c4d695498f4f95384ca2931a2ac78fa413018d76706f8c0b942c8b2e14528af5422488253e4f87117d9984dd6e9a83706a158363951382e855e682b4409c80d6e2cd801a738e7fb97f427e7c88e17b6e648c7a27407e79242877780444a37803d67a77ae751e7645548675496e46721dde7c6fb534a5
  | 5, 3 => 0xff328e7bff2b3908fdabc640fbeed8b9fba093abfa833020f9f4a984f9a1d4c8f93766bcf7ac6f8df79ea3dbf7874988f18e07f4ef793612eeb8e6a2ed9e7a35eb92e035e9d512e5e92639b5e8c09d8be8496712e82928bee7033ddae5959197e4537499e20e9909e1d1785ce0dfc482e02bd928ddfe8cb7dd996b19db4b8ae1da720a6ad9b2f66cd954a6dfd8c62043d6116144d46d6b91d08b1d04ce5bb87ccd8a5d61cd2ec1e2cc5cd7e9cc0e6fe5cb67a69bc938923dc7eddfbdc5d4b499c5ceb85ec3bf110ec3abbc83c37c78a7c26c9882c1281489c0442667
  | 6, 0 => 0x4822e58747fdffd542a4d7b04236b40841782dc641453e963f2ed2b23ee011903ddfac503c33c2293c2f2c4e3b0dd7453926cec838eb2da8389af75a36fc7e4e36c831cd3484217c3430462c339225153330c95131c95a622fbab18b2f8e5a1e2deafb612d8b32a72aa9c56e2942567f29186e5426b500b024708675242cad83226651e721764e6f1e20ac6f1d27bc3719df4e0419b565d91943b97d17b655ee15b7a7821599a88c12a1467011b6feb80fcbd32f0f9f7bc20f0569e00e1bb5fb0de22c090cbc72200b5e997d0b573f070b281df30b193d6e096d534707715fa306c62254064671b605ae739b04ef2b3004e11b6402587f5e02274ca801faf53b
  | 6, 1 => 0x9409aec993dd575c90f8d48d8f166cc68e7760288c26b56e8c218fa68b32a04a8b03fdee8af176718aecb0f48a2be46488253e4f8634cdb685d4c82284dfda7984de9fd17d4cefea7b62296b7b35d1fe7a88a8f4796b456979213a0578dcbecd7819e5eb77754fde74685c7d72db258872aece1b725c78906da0fbeb6d4e52e86c7376736a90c1b569d574ad69be318a68cf341768a0cdff6812476367a4e7bf6787a0be66a0421165eb532365788c126505540265007d2a63cca1eb6210ae1e5f0e35915e0f38715d624b6a5cd684815cb7dc245a555809582b078f56eb5caa56dcb0f55520dbb94d54d3a94ce1e6e64c93db9b4c8498174bd84eaf4a70dfc0
  | 6, 2 => 0xd279348fd0c273b1d0aa4ca2cfe6903ecf78fdf7cc0ede0ecc0e6fe5cb100c80ca0de3f7c79a7315c6330426c62e3ea9c5ea55e1c3c15dcbc2ba090ec28db1a1c10e1ee7c0e1c77ac0442667b9f5ec8eb9d7929eb9b45833b90b1695b88e7d9fb81aee53b8086e0cb6cffbabb6cb362eb378d4a3b3700d85b28a5633b02713baaf93ea70ae7b2993ae1cb33dadf05bd0ad39bea2ac1fffb2ac1b3a35aae054cdaa6ecab7a92b7524a5170262a503cea2a4e5cfaca403bdbda3a24136a292d48aa16944b89ec973069eb9aac29e8d53559e7b792b9c0957f79b89bde99aa3662799ac438898efb5b998532ea098029d5f979de812962bac2b95bc810195b3f9e7
  | 6, 3 => 0xff72cdf6ff632e55fe83d35ffdc6e3cffd4f6edffd38dddbfc7971e2fbc51578f9219bcdf687ccadf67be79df5584717f4d5c5ecf18e07f4f115197ff0e41255eff19a92edd6e09feb92e035eb5cfab4eaeccef4ead57825e9eab42de84d7c5fe83eca06e7895171e718df22e621e282e02c2911df8881bcdde55a01dc4a21ccdb726faadb1c1704da3f6721d9d1d6f1d7c1ea25d6beda07d54d5e5cd4191629
  | 7, 0 => 0xf9219bcdef945754cd2bd370cb7fe949c872f5e8b9f5ec8eb88e7d9fb0c2758fa92b7524a4e5cfac9e7b792b9c08994085d3f3cd7d4cefea7d2307bf5f32b75e4a8681083ee011903a2c7bed2957f7c71a3d9d911a38d8140c99170a02274ca801faf53b
  | 8, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaab5554000155540002aaa8282aaaa8282d50555055505550522222222222222235555555400000002a828282aa828282c444444444440000
  | 0, 1 => 0xa0a0a0a0a0a0a0a4444444444455556a802a802a802a800505050550505050aa000000aa00000141414141414141420202020202000004444444444444444
  | 0, 2 => 0xa0a0a0a00a0a0a0b5555555555540002222202022220000550000005544000000a000a000a000a155151515551515140002828000028284545454545454545
  | 0, 3 => 0x88888888808080800000000000015554a8a8a8a8a8a8a8a81010101010101010000aaaa0000aaab11111110444444460a0a0a0a0a0a0a0c040404040404040
  | 0, 4 => 0xaaa0aaa0aaa0aaa155555555111111122222222000000005050000050500000aaaaaaaaa0a0a0a154015401400140028002800280028001111101011111010
  | 0, 5 => 0xa0a0a0a0000000011110000155540002aaa8000282800000000000050505050a8a8a8a8a8a8a8a955544445555400008080808080808085050505050500000
  | 0, 6 => 0xaa02aa02aa02aa035555555414141416a002a002a002a005050000055550000a2a2a2a2a0a0a0a1540154455401544402a802a802a802ad500550055005555
  | 0, 7 => 0xa0a0a0a000000014001400154015402aaa8002aaaa80028000555500005050aaaa0000aaaa0a0a00000000141414148888888880808084440444044404440
  | 0, 8 => 0xaa0aaa0aaa00aa015554141555540000000000008888888d500550055445544aaaaa0a0aaaa00004440444044404442a8002802a8002805511551155005500
  | 0, 9 => 0xaaaa0022aaaa002311151115111511160202020282828284040404044444444aa08aa08aa08aa09555555555151515222222222aaaaaaa8000000044444444
  | 0, 10 => 0xaaaaa0a0aaaaa0a01010101010101012aaa8080aaaa80808055005500500050a8a80000a8a8000111110101111101022a2a2a2a22222225500550555005505
  | 0, 11 => 0xaaaa0808aaaa0809540154015415541402a002a002a002a5500555055005550888888888a8a8a8b11111111111155542828282aaaaaaaa9111111111110000
  | 0, 12 => 0xaaaaaaaa808080814141414140014002828202028282020000054540000545488008800aa00aa01555511115554000282828282aaaaaaac444454544444545
  | 0, 13 => 0x2222000022235555010155550102aaaaaaaaa802a805555000055555555aa80aa80aa80aa814141414101010102aaaa2222aaaa2225554555455545554
  | 0, 14 => 0xaa00aa00aaaaaaaa4444444400000002aaaaa2a2aaaaa2a5555555555445544aaa0aaa0aa00aa015511551155115512aa82aa8000000005555444400000000
  | 0, 15 => 0xa8a8a8a8000000015511551000000002aaaaaaaaaa82aa8555550500000000000000a0a00000a0a0014001400140016a2a2a2a222222220000000000550055
  | 1, 0 => 0x2a2a2a2a282828285040504050405040aa88aa88aa00aa015555555555554142aaaaaaaaaaaa2220011001100110011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x201003
  | 4, 0, 0 => 0x205081340205040840206120140204081140b0a00074020601104020504104020b000f4020b0a0e4060d080c4020501084020b0a094060108074050408074020601034020504034
  | 4, 0, 1 => 0x60d0a1a402060d194020601184020504184060d17084160201084020b0a154140a08074
  | 5, 0, 0 => 0x20d0a291b5020b0a2808523060d180750205270d085260d0a2425526060a212550d0a240307523020622185060a210307502060d0a2050604080f07502060b0a1f5020b0a081e502060d1d0f502060d181c5020d100f1b5
  | 5, 0, 1 => 0x20601080f523060b2f085020424080f50d0a082e075020504080f5022d0d0a1f502060d180f5060d18072c502060b0a105020d2b181b516020b0a0050d24080f075050d080f0750621080f075060d0a1d075022a0d0a085
  | 5, 0, 2 => 0x3602060d1850206350a1850d0a3408075060d0a1807502060d33085020d0a241d50206320a085020521080f50206180f31502060a211d50206220a185020d0a1811523020d241852302062118516020b0a0350206300a085
  | 5, 0, 3 => 0x2050d0a185020604100f502060d030f5160b0a0807502060d183a502040a081b502060d0a395060a183107502060d380f5060d100f07502060d290f502060d000f50206040a185232d0d2f0850206370a08516020b080f5
  | 5, 0, 4 => 0x60d0a03075020d24100f50206030f31502050d100f502060b180f5060a3e08075023d0d0a085020621100f50206220a035020d0a03115060d0a38075060d0a29075060d0a0007502060a18135020d0a083c5023b0d0a085
  | 5, 0, 5 => 0x60b0a18075020d0a24295020635080f5060d080f07502060a21295020d0a1f1b50206400a085020b0a080050206040a035020622080f536060d083f5020d080f1152302060d1d502062b351850206350a035060d2b18075
  | 5, 0, 6 => 0x60d0a4948506220a080750d0a08110750206470a085020d2b2418502460d080f502050d0a03502062b21185060d0a25455020604080f506440a0807526060a2531502430b0a085060a033107502060d0a425020541080f5
  | 5, 0, 7 => 0x2050408402060d182c5060d0a4c07506040a080750206080f135230d2f081b502060b030f502050d080f502064b080f54a02060d18506350a08075020d0a101b506080f3107523060d2f1852302060d18502060a03135
  | 5, 0, 8 => 0x206010a085060b080f07502040a24085024f0d0a0850205040a08502060d0a4e5060a081307526060b0a255060d084d075060b0a03075050d0a0807502060d1f0f50205080f31502060a1d3150002060108423020618315
  | 5, 0, 9 => 0x2050b080f502060d0a2950206100f315020d530a18502060b0a1d5020d180f1b52302060b18502060d520f502060d510f50205060408502050a2108502060d100f5060d0a1f0750206500a08523060d2f0350206220a1f5
  | 5, 0, 10 => 0x20d0a2410502050d0a10502060a2110502060d080f500020b0a00402060a293150d0a181b075022a0d0a03523022d0d1850206040a105060d0a5207502060a08545020d0a241f502060a211f52306222f085060d0a10075
  | 5, 0, 11 => 0x23060d2f1f502060d0a5850257060408502060d10565022d0d0a1850205410a08502550d0a08502060d33035020d2b53185020d530a0350205040d08502060b100f5020d030f1b5230d2f2408523062f2108502062b18315
  | 5, 0, 12 => 0xd080f1b075020604180f502060d084d502060b2b18502050d0a08502060d0a5b5060d2f083a502060d0a5a5060d180f075260d0a251b502060b0a2950d0a031b07523060d0859502460d0a085020d53080f50206040a085
  | 5, 0, 13 => 0x206400a035060d61082c502060d0a605025f0d080f5020d0a1d1b502065e0a08502060a085d5022d0d0a03523020d181b5020d24180f502050a0831502050d180f5020621180f50204080f1b5025c0a081150d530a08075
  | 5, 0, 14 => 0x2050b0a08502060a103152d0d0a08075060a086307502060d1018523060d2f08502060d0a515020604030f502620b0a08502060d0a1050d0a241807526060d250f502060a1f315022d0d080f5060a2118075060d030f075
  | 5, 0, 15 => 0x23062f0831516020b0a185020d0a08645020647080f5020d24030f502050d030f5020621030f5
  | 6, 0, 0 => 0x2060d0a082c60269060d0a1860206680d0a0866702060d0a18606270d0a08076020d0a240803602060a21080360206040d0a08602060a2f083161602060d0a0064a02060d0a08602060d0a6608602060d0a6508623060d0a2f0862302060d0a0862602060d0a086
  | 6, 0, 1 => 0x20d080f1b56d02060d0a186020d0a081b07602060b0a082560002060d180f51602060d080f66c060d0a0807600020d0a031b502066b0d0a18602060d0a1807602060d0a0845602060d0a6a0862302060a083162602060a083161602060d0a0362302060d08186
  | 6, 0, 2 => 0x2060d0a030760206710d0a08602060d10080f60270060d0a086020d0a080f1b6000d0a081b0752302060b0a0862602060b0a0860269060d0a03602060d080f3f602060d0a180f600060d0a1807516060d0a0807602060b0a2f08602060d0a086f6026e060d0a186
  | 6, 0, 3 => 0x243060d0a08669060d0a080766d02060d0a03602060d0a0829602060d080f07623022d0d0a0867402060d0a08602060d2b0a08600020d0a241850002060a211850206730d0a0860002060d030f50206720d0a1862602060d0a2560269060d080f602060a0818316
  | 6, 0, 4 => 0x20d0a2403502060d0a087660002060a2103500020604080f56d060d0a080760206720d0a03602060a080331602060b0a08186020d2b530a08600060d080f0756d02060d080f60275060d0a0860026060d0a25502062b0a0831602060d0a030f600060d0a03075
  | 6, 0, 5 => 0x2060b2b0a08602060d790a08602060d0a2f18600020d24080f5020d0a08251b60002050d080f500020621080f50002060d0a1d502060d0a087863602060d080f6060d0a080f076020d0a24080760206720d080f606770d0a0807602060a2108076002302060d185
  | 6, 0, 6 => 0x2060d0a087a60002060d0a18523020d0a081b626020d0a081b6020d0a24080f602050d0a080f6000d0a240807502060a21080f602060b0a0803600060a210807506720d0a080762302060d0a1862602060d0a186020d0a2f081b60206040a080f6026c060d0a086
  | 6, 0, 7 => 0x2302060d0a0362602060d0a03602060d0a083f67d02060d0a0860016020b0a08502060d08250f6060d610a0807602060d080f56602060d0a2f0360002060a183150257060d0a186027c060d0a0860002060d100f5060d0a490807602060d0a087b60205060d080f6
  | 6, 0, 8 => 0x8102060d0a0860002060d2b1852302060d080f62602060d080f60002060d0a03502060d0a08806060d0a08250766702060d0a08602060d7f0a08602060d0a100f60002060d0a38502067e0d0a08602060d0a100860002060d0a2950002060d0a00502060d2f080f6
  | 6, 0, 9 => 0x2060d2b0a18602060a210825623060d0a0807626060d0a080768202060d0a0860002060a033150257060d0a0360002060b0a185230206220a0860002060d080f5060d0a2f0807602066b0d0a08602060d0a080760206040d080f602060d0a081c6020d0a08181b6
  | 6, 0, 10 => 0x2302060a210862602060a21086000206040a08502060d0a080f6060d0a08072c6020d0a2f240860206770d0a08600060d0a08075020d2b0a081b602060a2f21086000206080f3150257060d080f6026e060d0a08600020d0a0811502060a0831076020d0a2408256
  | 6, 0, 11 => 0x2060b0a0807602060d2b0a0362302060d0a1f60206270d0a1860002060a081350002060b0a0350002050d0a08502060d0a085963602060d0a08602060a080f31600060a083107557060d0a0807602060d08180f6020d0a08031b623020d0a2408626020d0a24086
  | 6, 0, 12 => 0x2060a210818602060b0a080f602060d08030f600060b0a0807502060d610a0860206830d0a0862302060d2f0860262060d0a08602060d2b080f60002060d0a1f502060d0a4908602060d0a083a6060d0a08074860002060b080f5060d0a081807602060d0a03296
  | 6, 0, 13 => 0x2060d0a2f08600020d0a181b5060d0a080307602060d0a8408602060d0a081e60023060d2f0850206270d0a0360002060d0a52502060d0a037661602060d0a1860002060d0a10502062b350a0860206270d0a386060d2b0a08076020d0a24081860205060d0a086
  | 6, 0, 14 => 0x20d2b0a240860206720d0a2560257060d0a52602062b0a2108602060d0a2808602060a082531602060d850a0860206270d080f6
  | 7, 0, 0 => 0x2060d0a080760002060d0a0350269060d0a08600020d0a081b50002060d0a1851602060d0a0860206270d0a08602060d0a0803602060d2b0a0860002060b0a08502060d0a081860002060a083150257060d0a0860002060d0a0852302060d0a0862602060d0a086
  | 7, 0, 1 => 0x2060d0a2f08602060d0a0825600020d0a240850002060a210850206720d0a08602060d0a080f600060d0a080756d02060d0a0860002060d080f5
  | 8, 0, 0 => 0x2060d0a085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcf5d7c3fe000f5ff8a2af7cdfca4a5d930fffcc28ab5f30a2ad688208
  | 0, 1 => 0x25330a292977df79cf07f0094fffff90f000036b33d7590800002d689b3c
  | 0, 2 => 0xdac00003fffe28ab0a2000243c0000420c80d6d7cdbbe0a0075d6d6cdbbe
  | 0, 3 => 0xb5a26cf00001d756f7f9b2c00440820f007ffed6ba649909166da4201934
  | 0, 4 => 0xdefcffd7ffcdbbeb5a208234332000fffffffe73c1fc098c075012976441
  | 0, 5 => 0xdac00002c2ba000f0ff80000033d75ffeefdf7ebfe0824a4c91076b32000
  | 0, 6 => 0x9cf17f0bffcc28a9ce07d034332000daddf7de7bc1fc3630f80fe73c1ff5
  | 0, 7 => 0x25330a2a6301d40f1ff80283c01ffff0ff800000000004a5d930e5281b34
  | 0, 8 => 0xbdf37f2bd7fe28a000c910673c1ff4faff800129724c194f00a037bc5fc2
  | 0, 9 => 0xf2ff800ed68db3e908cf5d64201934bdf27f23fffffffb5aefdf40001934
  | 0, 10 => 0xfafff5d49488208f0ff82098c3e03ff0ee8002c289934b5b36efa77c1fca
  | 0, 11 => 0xf5ff882273c1fc0630e80f67bc1ff5b5a26cf2d689f7d253ffffd2976082
  | 0, 12 => 0xfff36efb6b01d40d0cce4d03c01f7d94a07d03d7fe208daccf5d6d689bbe
  | 0, 13 => 0xa00130fc3ff934fff37f2bc3ffd759cf07fd36b01934f5ffecf3fffbffd
  | 0, 14 => 0x9cfcffd52944082fffffdf7ffcdffedef07f02f7c9ffcdef00a03d7cc208
  | 0, 15 => 0xffe20822f7c8288ffffffffebcc00005000a28840c00affe26cf00032035
  | 1, 0 => 0xffeefdf66301d74bdf27f23fffffffffffeef90836003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffbf7f83fec10e0ffbf7c73effcf0059930ffc0102000fbbf3ffe99830
  | 0, 1 => 0x338f3c01667cf1cf87f000330c1000f83003ff31c30ff8460c3fe99b3c
  | 0, 2 => 0xff33cfbfffffc30ffa660c003f8c10e30400c3fffffff1f004083fedfbff
  | 0, 3 => 0xff8460c000003cf007b9f3c00460c31f004fbffd674e3ff95e3cffe11830
  | 0, 4 => 0xfffc7fc3fe99b3cff0040838330c10ffcc70c07321c001cc870000166400
  | 0, 5 => 0xff00408383fec10e0cc30400330c10ffee7cf383fec1000481003ff31c30
  | 0, 6 => 0x1cf9ff0ffccf3ef1ce87c0383fec10ffcc70c073e1fc3e30780fc73e1fcf
  | 0, 7 => 0x73e1fc0e0ffb07c7c01020e0ffbf7c00ce3cf00481003fe91b30
  | 0, 8 => 0x1cf87f0383fec100059930c73f9fdcfffff0c001604c000f83f0073e1fc0
  | 0, 9 => 0xe0ffb04ffe9fb3fffcc70c3fe99b3c1cfa7f33ffb9f3cfffffffc0298b1c
  | 0, 10 => 0xfffff0c0008830ce0ffb34f8c10030e0ee3043fe99830ffa66cf073e1fcf
  | 0, 11 => 0xe0ffbc7073effcfe30600f07fe1fe0ffb7effffe99bff00ffbf7c0166400
  | 0, 12 => 0xff8460c3ff21c20ffcc70c07c0132c1cf87f03ffffc30fffffffffe99bff
  | 0, 13 => 0x30fffffc30fff87f8383fefdffffc7fc3fe11830fffffcf3fff9ffc
  | 0, 14 => 0x1cffff7c0000000fffffcf3fff9ffcfff87f83fff9ffcff004083fc01020
  | 0, 15 => 0xff004083fc01020fffc7fc3fc0102000000f3c000e00fffa66cf0001e01f
  | 1, 0 => 0xffcc70c3ff31c30fff87f83ffffc30fffffcf00006003
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 134 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 134 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 134 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 134 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 11
  | 5 => 271
  | 6 => 265
  | 7 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf8d99ad8ee09430aeb58bb3fc4e497fda73c3cb7a710d96a721dde7c5e4fce9b46b3380a36b9e0fa32b09ae2
  | 5, 0 => 0x38273ae438080c4436d703ab359d0d1e32fafaa63250dcf1323a3cf631c95a62316db36d316304a6300ad86e2f8141b32eab98122e1b71dc2def36912d6b6d152caa608d2c2707b22b2ff3a62a695cf52a685aec2a1beedf28a503c928442205276bbfd82755477b261cb16d2583e21c255adc752495b66f241b3190233f3a98231d0992226651e7207ff7ad1f488f971e7777381e2067b81df507d01afcfc1b1a3d9d9118e1198a1808b75d17f23f0017b655ee1498939e12c7f420118e0b63117fa3d50ef75dc40e311d910d58bb640d4243070d0e8d300c99170a0c1a55ad0af87e710a9ddb3705688bbd04d4737d04834add042c533403f5a1150210b157
  | 5, 1 => 0x76f28c4275f683a575caea127573517f750af4817256dfc470ff444270e26c32708851866ee2a9f66eca3d306cb2bc186b9e74806b7311336a1eef1869be318a68cfb5286812476367a4e7bf6125490b5f5cbf455f0e35915d624b6a5c62d3585be37f315bb7e59e596cacad595b8f7f58e5eb06573a00df564f3d6754a3534053dc6b4052291b524ff9b6ca4efb8ecc4e54fc3c4d00c2bb4cfad8264c93db9b4bb708f84ba93d464b8432d74a5df82d4a2eb96748b3daba482203a647483cca463a0c2645b20de84549bad1444b92d34379a1d54275632240bf71083f6de0e93ddfac503c33c2293b8c9aa93b365f453ab4f5f03a92fc213a895c5d3a2c7bed
  | 5, 2 => 0xac4b1ebbac1fffb2ab543395ab0bb81aaae054cda9a85b4fa8db13c4a6e00235a6b49ee8a5ff7e96a5f7b527a3610788a220157ea0a4379c9f3174549ec973069e7b792b9c5ab4509b73e16f9b52d6359b1d35d59ac7fe6c996b274d990929c998532ea0984e780d9815c15b977cf9ba9751966d969c761b95bc8101931a07ce9070b0a2902ee17e900bba5d8f40f8b08f1df8f58ea2c3758d1825608cccfdc18ca19a748c780d538af1767189216adb86c5c08c863e8df1862cde2985d3f3cd837bcd0082b6317d813e4b917fbaf07a7f75ae5b7f28cd6e7e8fa0dc7e02eb137dd1d49b7d4cefea79a8bc94794a6ddb79213a0578a42ebf77754fde7762b811
  | 5, 3 => 0xee3e12a6edf8505aed5d92dfed029450ec2a3223ec13b9c6e9e29ca1e9bf9fc2e6de7c9be6c11781e64d45cfe621e282e53c4c87e386c55fe37c88aee14d2426ddfa8a64dd5d5476dc032654db1c1704dae7bc75d7a932b2d6ea3d54d6beda07d69d282dd65ec38ad60b7d9ed530cd1bd34a8e6bd2d440fcd1129f93cf78fdf7cd2bd370cc4e4797cc3a415bcc0ede0ecb7fe949c8c66d5fc8b41360c6fbbb0fc6330426c5e69383c34fe5e4c114940cc07e7189bc4bbf16bae035c9bab73c10b94478c8b916002eb88e7d9fb778952fb6cffbabb58dba78b56e9eecb4e09519b3700d85b33ef3ddb22418f9b21c052ab176cebbafcae494ae62948aae4c185b
  | 5, 4 => 0xff516e6cfe8898dcfcc67e8ffbbc19f3fb20e4ebf9f6bf98f687ccadf53f366ff492989af3fe8707f36a0a5df2c97a31f0e41255f0b02ca1ee6ac9b7
  | 6, 0 => 0x41c788de41add2ab41682c4a40e93db440d4c2e94082b7d0406beab53f087e6b3ea55e613db5c4253c09d9fe3a7cbc833a57df3a3a2c7bed38289a4e364db46035c232b4345db57f33f56268307d68702e29633b2d4f1bbe2d2ffca62bcc83902b00e1f52a695cf529fd525229e206dc2957f7c728d6cd9d27dd5e9b26d2e27b2495b66f244abdba22dd9ca421fd933320b8053b1fc573c41f7c0f2b1e19899d1dec13431b5608241a3d9d911a38d81416fe44cd1543760313afef9c133c174a12c6d92712ad228512461eb0106662df0fda308c0ec1d57b0df60a700d603d620d4f12330c99170a0b1203990a0c1598095c70c30838bf6e040787cf0043396a
  | 6, 1 => 0x85d3f3cd8463c87c8360fb6582f9f79082b6317d8176b9758159b529802176287deca0477db42a847d2307bf7d1800dc7c4ebb707b7659437b5fe0e67b4d420b7aa9ae6b78090367715531f5709df2ce6fa947ce6e2155f26db4f8616d738d916cd73de568e5567067f6157264ec89ae6304fc68616ad6cd60f9d286604830345f87fa5d5f32b75e5e5d17965dce554d5c9b55a65c4358d95c0800fe5aef6b7f5a1eb8ca586bdc58581a250b58003a80547c4b6f5468780951b8614d5134d6174e0866dc4bb708f84b6220024b4bde274ad47ae34a8681084a7d49104a759e8448e9f6c247cc3cf74563143145093d4044bac60c445e367d4217d4dc41d67327
  | 6, 2 => 0xbc7c23c6bc544f51bb3a59e8bb297764b916002eb89ae6efb6ae9b28b4e09519b4cb6d34b36758b0b29a675cb26930b2b0c2758fafb786ceaf3f809faf187d59abd77041aab66ca2a9ad1fc7a962e3a7a851b229a82a848aa7e4669ba6151fdea48f84a6a2130047a1bc92ada02e17639f91547c9ec082bf9e0b5b939cef1a329c0899409a44a59199ffdb2c99f2e1fe988dc7ea9786bb5b9564aadd9560467f9382530493787a549373b4d791ff3365916bde1b915cd87790cb0ee88f4fdf338e9d958c8d99ad0a8cc61c418c12a5af8be7ff488b97bd508ac78e468a016f898973a6038905b24e889565868759c82787271ee186b9d330861b12ef85fd3e04
  | 6, 3 => 0xfa0a1801f89ee378f70f6671f66b0519f65de482f6065acbf4d7710ff438b0cef34d38eef20d8e09ef945754eea04230ed2bffb1ebe9d19bea4e3e79e96adfeae7de3c41e797c824e7659ee1e707fc9ee640298ae3fe4f6be36f554fe3289260e171decde14ac1a1e12916b5e106bd8ae0d1f76bde55da72dc5800a5dad059f7dacb947adaa5b390da9ffae7d91faa53d88a11b3d86d9421d70f1a9dd6177c6fd5a49964d33fdeebd21eafadd12cf0efd1229a47d0d7ae80cfa6652acea83d2ccd2bd370ccc0d89fccad6bd0cb7fe949ca011d10c9d5837dc99bfe23c872f5e8c492eaf1c2a3927fc28d1a22c17fe893bea2891abe66fc16bd4a6355bcda4e93
  | 6, 4 => 0xff698a0fff679edafdfd34e7fd6d7d12fc7768cdfc0dce55fafa2682faea9ba0fabf3853
  | 7, 0 => 0xfd6d7d12f438b0cee96adfead1229a47a21300478159b529616ad6cd4a759e8420b8053b12ad2285
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x284000042080000041000000c2000001040400050808000210000192200000084040000000800000020010020200100404000708000040100000000000021040a006490000006101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x600844008020
  | 5, 0 => 0x3014032d48180005292641d4a5186832508398a4
  | 5, 1 => 0x134007a52d4a00c6a5ee128034340d6b469524cc
  | 5, 2 => 0x324005a14848cc34a4ad6894a2250d310ed33483
  | 5, 3 => 0x4b4a9525236992a318c02bd006a988531e9310e7
  | 5, 4 => 0x621296ac6a520886a4693246010cc44a1296a4a0
  | 5, 5 => 0x5b00420c4d694874098840c63208842000003d03
  | 5, 6 => 0x4a58c18c8f290e94310d28da47bcc349d0631906
  | 5, 7 => 0xa1a631990780a540d2003d081a1ef515a552523
  | 5, 8 => 0x18c61a4064bd261a1ad
  | 6, 0 => 0x48c711a5037a0694a50c30c694a46518d2949463
  | 6, 1 => 0x4246348c690252318d284a1431950848d2d44928
  | 6, 2 => 0x48d2848d293212318d236a469421094a5234a226
  | 6, 3 => 0x4a0844a06348d2d4a46a425281a01218d2450d28
  | 6, 4 => 0x48c124a06d1a52920de84a06990d294246343180
  | 6, 5 => 0x425061a0638a5891a5e34a52d4a523625454a528
  | 6, 6 => 0x4c8691a5e35c4831a52948ca348d234a46928de3
  | 6, 7 => 0x1a12d48c63611081a509025204a4691c52348d49
  | 6, 8 => 0x34bd0918d29
  | 7, 0 => 0x1234a5231a463
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 1 => checkCutEntry dom_38 roots_38 5 s ws hint
  | 2 => checkCutEntry dom_60 roots_60 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_16 : ∀ i, 16 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_240 : ∀ i, 240 ≤ i → i < 247 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 240 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 247 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 z5_240))))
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
private theorem z6_224 : ∀ i, 224 ≤ i → i < 232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 224 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 232 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 25 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 25 → Z 7 i = true := (range_split z7_0 z7_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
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

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 9 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(4, 0), (32, 0), (5, 1), (33, 1), (6, 2), (34, 2), (7, 3), (6, 22), (6, 38), (7, 23), (7, 39), (12, 8), (40, 8), (13, 9), (41, 9), (14, 10), (42, 10), (15, 11), (12, 28), (13, 29), (14, 30), (14, 46), (15, 31), (15, 47), (20, 16), (48, 16), (21, 17), (49, 17), (50, 18), (20, 22), (20, 28), (21, 23), (21, 29), (56, 24), (58, 26), (60, 28), (62, 30), (33, 35), (34, 35), (34, 38), (36, 38), (37, 39), (41, 43), (41, 57), (42, 43), (42, 46), (44, 46), (45, 47), (45, 61), (62, 46), (49, 51), (49, 57), (50, 51), (50, 54), (52, 54), (53, 55), (53, 61), (62, 54), (56, 57), (58, 59), (60, 61), (62, 63)]
def r1sG : List Nat := [4, 32, 5, 33, 6, 34, 7, 6, 6, 7, 7, 12, 40, 13, 41, 14, 42, 15, 12, 13, 14, 14, 15, 15, 20, 48, 21, 49, 50, 20, 20, 21, 21, 56, 58, 60, 62, 33, 34, 34, 36, 37, 41, 41, 42, 42, 44, 45, 45, 62, 49, 49, 50, 50, 52, 53, 53, 62, 56, 58, 60, 62]
def r2sG : List Nat := [0, 0, 1, 1, 2, 2, 3, 22, 38, 23, 39, 8, 8, 9, 9, 10, 10, 11, 28, 29, 30, 46, 31, 47, 16, 16, 17, 17, 18, 22, 28, 23, 29, 24, 26, 28, 30, 35, 35, 38, 38, 39, 43, 57, 43, 46, 46, 47, 61, 46, 51, 57, 51, 54, 54, 55, 61, 54, 57, 59, 61, 63]
def mpG : Nat := 0x3fffffffffffffff
def pool6G : List Nat := [68437049081856]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 1
  | 5 => 103
  | 6 => 1451
  | 7 => 2296
  | 8 => 534
  | 9 => 31
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x90eccab1
  | 5, 0 => 0xa50e0013a3f8318fa12246a894e522ed93f1264893a3d6288d7c21628903dd2582aa7b327eb3391a79be82af79491e5f77411aa873c1348c6f2fb4ad6bd02d7869f0053663a9dc12625d6c0561663a5e5fc0a7d65b3d470758e2720a5760ede25706741956e583e2550d64fb54b775fc52d76e814e5ffa534dea96034cf2829347f06550460848ac459b0083455d6f5d437491ef420376964142e638406bdf933f63c9a439f36b6d37a4c55f3607b20235ff067a2e4e0a212d8ea8922c46d49028796e6e249ac4bb243488c5221f72de1df3cfd918d661a31503ff1314ff0af41157e29410a387e60b5bc3a909139f03087afab20805966203e5aa5f005ebfa9
  | 5, 1 => 0xfed57090fc7f3587fa6d082df6fa2526f1c4d214f0e42c03f0b4b41ff03ab4baf022b261ef97bbf6ee59ab4beae89df6e1f564bce185c320da13650fd8baeb6fd72dfab4d38ac6c4cfbb456bcdca76dfcc8a30b9cc80cf04cbba5e02c767ed6cc69812f8c445a2b6c2001888c13f3733c048eff6bdc36b98bc094b7fba145690b944a5cfb9142c06b2764eebb122dd52ad5bb564ac7cc082a930b956
  | 6, 0 => 0xac724350a41853d0a37f7380a1e25dd0a1cdbac0a17b7bc09dc48e609c9d858098e81830973c22e096d7272094cea00093b0d1608eb872b08dd809408dc42e908c0b91008ab979e0871501e0811f5760805f1d207ded75c07af4ab107947bff077c2f5d07487276072024ad0718811006b88b4e06aeffb8067f2d25065a4eb8062103c70614dd7b05e0606305d5f1bd05cff2a205cd66cc0574148604ff306704ddfc3904d748bf046fea3e044e346f03dbfb64039dc32e03186e3403027fae02bd90c302b97cd70234b7e302097eb501d2c0cf01985f4f016815f201342f08010342d100e5a7c700d7c82400d2cf8000a9da51005dd715005947be0005c0e2
  | 6, 1 => 0x184e11731839a8d4180feea417e2da6717e1c61017dd7e6717c8c30a1794fccc17632cab17437e5616f36ad016eb143816e76ef216c97c36169832ca162d332c161caf0315106d3114815db31463c738138d7c50131fa172130e634712da71111229baba120a9bf41204c39d11fba88611cb3f1b1175709611709c8b10ec083710780dcd1074ea591068fa960ffe786a0ffd34f70fe1972d0fdfa9460fc78b5f0f7077cf0f6eae600f33e8070ed6d02d0e76b1400de970820d90725e0d63938a0d38a36b0d128d140cfdce640cc6f0a60c9626280c8908750c5904350c2d57bb0be08e660bd6cc060bc7aa0c0bc384960bbb109b0bb47f430ba9f6880b8832a5
  | 6, 2 => 0x229ac8372279c2ca227319bc221bcd3721dfb6072183523a2172624f2163abc0212d446620d206382090346220877daf2072fd272020ce511fead7aa1fcbbec01fa2598f1f869aad1f7f0f911f36f5c01f0af5da1eb2ba241e98aafd1e80fff51e7949b71e2075a61d92a9951d927d751d9109081d6ab2601d69d3b61d56629c1d4e5c801d1f62211ca0898e1c9206571c8b13641c767c7e1c6351131c23a3251c1651b91be88f401bd2f2141bd1af411bb9e3c91b4f7cea1b45b04a1b23941d1b16e1061b022bec1ae876dc1ab4ed6e1aad9a681aad703d1a9cc1811a41bf8e1a236b07199319ec194d80aa18f4436c18c1703d18a2b7d3189975f9185a63c1
  | 6, 3 => 0x2f3849de2f1ce1462e939e6d2e84d20b2e763fe42e2b560b2e1361f82dd4022c2db4a3e82d72543a2d257bdb2d23dc9f2d224d182d1100d02cff0cf52cf578632c1e78a62bc1682f2b5aa06b2b34b8ce29d5c72d299bd139297d808129343f6029305f692861d30a28425c722811bf8428078ae027cd35bc27c02ee327adbe6d27a47dc5279cdb15277748f327648091276173632716b92e2712bcd3270bc9e026f732fa26e706882673bed62650c2f1262444c42613751d25cfee9e25bf59d32586a6f725434ea92535339924fb25fa24bea06124b795122473371a2401338a23fa63eb23c205022395e1a8238c74ed238b532123825075235d69e522f62b1c
  | 6, 4 => 0x3868f1973848f69038426140382b393c3829b27137e6889d37cef18637bf0323377d940e3762373b375fb4b03750d53b3713cfdd36efc7bd36e5e2ae36ccca5636c6833d3682266635bda828355a77f5352e08f934c1515934ab725c349969853479ec53345d3d25344916953440720c34206a75340a3c8833f4421e33e9fd0c33c29bac33ae8e363391daa3338bf00c337f537e332cf3d833228c4b3302af6632b8271a32a25130324e6e6b32392203316c83de315a3819314e74ad3145e8073137f2fd312a7de830eac66030bf76ca30adb01a30a08a2e308302bf3068b6c630281122301eaee8300f29dc300242112ffe43a12fa4b6992f7c760e2f5235d8
  | 6, 5 => 0x446f06d14457622044404b2043f9241943ac65e74384e8f243467c68430cc6d7421df47342147a4a41ad41d9418b1fd741857df24176a246416c13bf4152b665414c871840b8024b40ae46c44034094e401f19c740083d583fc36b753fa0cd4b3f9430bd3f75a4123f5495013ef1a0e33ede31f23ed2a9ba3ec13b5d3e8001de3e545f9b3e4312d03e3a9b2d3e0be0443df918053df2e9ed3dd5be8c3d87b6863d87af4b3d501f943cffa39f3cf1e6c23cef37673ccf24e73c8cc5143c833c223c7fead03c75b9723bc782f23bc72b143bc609043b733e133b4041c63adfaeaa3ade9a473a472fa93a01809939f36b6d3975a1fe39062d5738eefaba38b9871a
  | 6, 6 => 0x509c56115091c78a5089445a5075d349502684de500c15524fec30b54f9e1fd84f58ec474f208d5e4ed6533b4ec50c274e5c6e604e5aa8fc4e06ce154df85d854d9e97ee4d944a524d90f0214d8034d24ca8028a4c9d8aef4c7f55594c303e9c4c0e9f594c02ddc34bb1fb574b65e3d64b5f59084b5914274b34cbad4a962a734a615efc49c7576049a6cd21499e04104927a3b24906c40148f8a9ce48d00f4148c3c10b4886d9cd4884ff7447f1be8347ef7c174762cde54728a7ec470de64b46feb2d346be02b04678cca9466eca67465c0ce845f3cee645d13f1e45c8b9bc45b9dd424593449745691666454a3736453e217445079fba44ec8a7e44781aef
  | 6, 7 => 0x5c25d8dc5c0c38765bf8e8945bf218915bc49eac5b86997e5b6ccda55b5ccbfd5b3ec92e5ac99c475ab1caa75a3afc165a18a20559b6027d59727bf1590d85da58fb75be58e823a658da68cd58c91a2e58b7d6b35865e3bd585d9551584710bb5829c17a57f5d1b057d8de9a57d2eb3157c656575766960f57530fc357344c96571597d556f4926856e3462056c14a4956b928c75693412a561b06ea55f9154555a020b2557d6ed355710092554c12da5546d11d5542b77354bfc51554108acb53f2d5a053f2653153aece40539836975379a0045348932b529601c3524bb3be51e648c851d64f6e51a34481518b81fa518003bd517e93725169442150b440e7
  | 6, 8 => 0x674b0f4b671f158c66d70b1c66a03680662236cb66152a65658759306574142464dc275264a8443f647b1e35647a848d6464b5b36412789a63ff2d1063f63a2d63d3c5e963a68ecd63a32de6634929d56338d7f56323ee9d62f8235f62c0bf9762a70c3c62367d606205b8a861ea2e576194bcc76191487361903cfc617711be61744f8a61347c8b60e56e5360609f6c602339e2602208c8601f9b275fd14bca5fc085775fbbc5815fb8a1315faf886c5f98fe465f4667aa5edec28d5ed3ceec5ebc05465e8586455e5855695e297f015dd0c2ee5da58f085d94e0fc5d5e355c5cff39285cd4f4b65ccc6e935cb85beb5ca0cc505c9e21995c69eab75c68b24b
  | 6, 9 => 0x71276455710456be7101844470dc946d7067f20d703bade7700fd02d6fbeb3a66f9b5f6b6f8b64b96f756eea6f3b5bb66f2fb4ad6f1c7c866f0729e56eba5eb56e9964796e80569c6e4a603f6e14bc7b6dcdab2c6dcb69696da625b26d64b69d6d61d3186d470c276cf772886cc754cd6c7c38a26c6364ca6bec86436bdd06d96b6457926b60b24c6b4668aa6b29fc906b19ebdc6aa4d6c06a9850736a8a479b6a790fc36a30946469de8a3a69da82a869ba6c4769b5ace169b020106978fd32696e6879692b9b406909aeda690356a668cb3d0968c3e63368bf5609689380ad680c2c6667ee57c667e8961567cd525967c52f3d67a7c3766759fbd66753a66d
  | 6, 10 => 0x7afedc2a7a929b127a276daf7a1da1bd7993820179826f5878f2d2ae7878508a7870dfc5783bfb9e780f25027805b8477804967b77fc134b77f9f68f77d451fa77cfc2b477ac6187775a5d0f77527a2277140b917707b00976f3062476d6cb9c76c30e5e76c281e276b79c83767e8b88763b396a760283ec75fcbee775fc9594757ce86f756b2c7675634e6b75401b8e752a4f35751e418174c0d74b747401c874319b637426650b73da0c7c73d55e9573c09f8e7395f87e736a853b7362ee9e7326169f731a29c5727478777273e7a3724e0006722aedf371c79fda71c2aaa071b9291471b064f17198a57b716a0705715a60a2713b986d71351335712d2ba7
  | 6, 11 => 0x862bcfb08613ec4e860894ad85d8b66185cd917f85a32541850e48778502c5e984d1044d84c3319384b067b6848ea25b8487b1e484840ff7847846748406e0c483f869b4836b2d3a83351f3582c006ba82b1981f8258a09e824b99c5824165958224999881b9846c81a530818154653881467b978138db5f8105058180a180358097bc00808664a9804948547fd3e3c57fc84f5c7fa0ce427f8e61347ec0e61b7ea71b877e920a657e7b7e737e4f0a877e42dbef7de5b85a7de2d01b7de015927dc4aa817db76aee7d7ee4447d0fb3ef7ce80c8d7ce6de657cd997b77c7b05377c6726077c53574c7c39723d7bf08c4d7bdd9d837ba2a7c97b95e0f47b850d3a
  | 6, 12 => 0x92ab65e792725b5f9262cc9d9220b52e91dc9546917a08c691687ac19153f034914ae37791405e2990e5e18c908810f38fe159a58f6ab1688f62a83f8f32b4038eed1ac18ed6d3d98dfdb80b8dca5a838d9d80ad8d82747e8d7c21628d78d41d8d013c308cc239ea8c9304e78c7b9b8b8c79518c8c34f92c8c2fb1558bdf76a28bd7fdf88ba33e738b889aa58b4694da8b3335698b0e10c88ae60c5a8ac708988a1842d68a17891b89c6fe5989934eb2891e8f898904176488ff8edc88c259ef88aeeafe8897c2b0888b5a6988837fe2887512ce8870ced6884220738833cb79882af6ef87ce880587c73aa787a3083e8789b3158710d161864b202a8642e26b
  | 6, 13 => 0x9e54c05d9d6f8dd89d6c73f59cfa97769cf652ac9ce590ba9cd992099c8f350c9c7a214a9bdbbf439b9029349b73fd8d9b6aeacb9aaed9bd9aaa84a99aa3f4089a41fd169991f5bd98fd03fc98c15cf298a37ba19895c533982d276c98137f2497e1aa829782f6d397829f1e9742cf45973b8f35971b62369710cd4c96eae2a396e856ea96c5c46496c4e487962160eb96092b5795f0966d95d3fc3395af4c2995a264ab952234df951ea9a894fc41e094c3c83d94aef9c994aa8ff194a8842494985d21947d4195947b3dcf9477465e946a4179945a749e93fc067293d3478093a73dec939344d9938265609378f8af934dbe769340adc992d1b60792cce65d
  | 6, 14 => 0xa87e5bdba84dc3c3a8296009a8149eeba81179f1a7f2e35ea7c5ae63a7b7fdaaa7a17bfaa789b03ea77fc80aa7013025a6cda0dda6b5f9aca68906c9a64d4a87a64a919aa6402a7ca5d6f048a5afe2d3a5a10373a589fb36a5682644a51c1025a50e0013a4b3c504a48a7466a48558aca4333884a41b7748a412f115a3e5b5cba3aa9489a35559c1a34f9695a33e4f81a2df2fbfa2ae775ca275c381a265ca66a25d70f3a2432515a1fa7a86a1d71832a1aa5196a16a5ee9a16557fda1610246a128945da0e650e1a0df5bb0a0c54b74a094c732a0648877a034b410a02ef1589fd5ef249f77f5609f1260de9ee9e5df9ed8e4549e8c19fc9e72f1e99e648b67
  | 6, 15 => 0xb2e973cdb2cfc140b2bdab8db2a8c5cfb2a71e03b2a6e153b29f3db6b2949f3fb25d9fb9b2548d77b228b557b2265540b21465c3b1fb8b67b1bc434fb16e14f5b1671d09b145b1edb12f91bfb11a0faab0d1589cb030b592b021b9efb01d657ab00cbde2afbfacacafaba2d6af26726aaeff26a4aec57826ae93a791ae7d4391ae4dcabbae2f45d7adecdad6adc8026eadb94f10ad8cc317ad718f8bad4f6babaceed298acda28b3aca9a471ac924c0aac6c646dac4f2198abf6f20babf6dee8abe3e176abda313cab6f6549ab6148f4ab4a86dbab326c21aac2f6d8aa7968a6aa73c585a9c670d0a99a94aca9431178a93ba6e9a92c5d6ba921b017a88cbe52
  | 6, 16 => 0xc13bba2ec10dd485c0f57bfcc0ae2b27c04d6cd1c046feb0bfeec2ccbfebc1ebbfb8c9c5beb7683dbea97c7ebea65e18be6aa271be5b25dbbe37b378bdce4bc2bd91589abd8d59c1bd4eb263bd15339cbd0c01ccbca96bd3bbfba6ffbbea45febbea154fbbb3c033bbaeda96bb9858e6bb921a39bb70d935bb3ac011bb071e48ba9b7a25b941dd59b8e5d0ffb7ca31e6b7b41461b7a54c3eb6dd8059b6ce3787b6c9d9dab663ed59b64de0dbb648c4fcb61deb66b5cf34d6b5c841e3b5b3aafdb5a8a887b59e7462b59b6398b563058cb55eb1adb548df13b5153e29b4df8a34b4c1c9bcb4b851aab48817e2b4431efab416957fb378c010b320fb34b31ec055
  | 6, 17 => 0xccf5d102cc4d9554cc4808d1cc2fb643cc15d652cbc0cfc4cbb89689cb8b9ceacb05cc37ca88d169ca7a13c8ca5e1358ca07417dc9dc91c5c972ea0fc9476eb1c93a1aa5c8ff8ac0c8e9a661c8dd1f42c8bad170c8ab29a4c8591fd2c85755e7c849ef2cc839e2e8c8381a65c80f3bd8c7e3c895c790af35c74f9d50c7302ed1c71e2d89c7173d37c6e8fed5c6e050b9c6df701ac6d45101c6aa50c3c6330e61c580f5b6c5780db7c569965fc4e13567c481f305c47b0012c466692cc420329fc41e0110c4021969c3ecf03bc367ea5fc3643b0dc3532864c2c40f8dc2b4ea12c279c2a8c258bd3bc2496affc2313796c21eef70c213f922c1c8e205c1c29d24
  | 6, 18 => 0xd68b91c5d687026ed65e30ecd62c8be5d61c5f22d5cda892d5c6b59fd5bfbef1d5b21eb9d5228ddfd505338cd4ef0f42d4c6df8dd453270cd44d97c8d4281106d3ed19f9d3c91918d39a9cc0d356b067d302fea6d3013d66d2fea2bbd2f3f567d2e6e958d2db097cd2d4efb6d25f6a95d25c1375d250a12bd23c4106d22c2939d1fa9636d1e3bf41d1d656a2d173c14ad1614fe7d152db11d150b871d12e057bd0883efcd03f1b38d0126fccd00f2052cfe4f76ecfdb7287cfd33ceecfc97c4fcfb4cccbcfaa9d1fcf9c7943cf56e001cef02630ceeca076cee15a5ace773a63ce33565fce057dd4ce04c57bcdf805d6cdec39becddc37a7cd92739fcd35a08e
  | 6, 19 => 0xe3abf75de36d4543e3665e1be345bfc9e30450b4e29215fee276fb65e21032f1e20486b6e1fbb7d8e1faa381e1f564bce1edcc08e199202ee143ba99e13de02ee138c8ade082060ae01b0a4cdfdba66adfacc775df3c30c7df30f6fddf189749de762b44de15644ade074e2bddfce478ddf89c80dddd0561dcf34084dcf105a5dce3eb96dcbc6a32dca43a49dc645cdbdc364279dbcdd0b7db49717bdb201448dab57361da8a71d9da81d807da6c7b3bda3e5b19da09b614d9b212b1d9878bd1d94628e4d936b924d9257210d9112f75d8eb4b73d897bd76d861013dd7f54266d7f23231d793f303d75f0867d7319e81d72dfab4d721b0fbd71e71c7d716abd5
  | 6, 20 => 0xf0661488f05c7552f0222ddbefde1ec6efad9fc1ef902c73ef7b3b5aef33ef06eee8ce0eeecd390eeec5bc58eeb87b7bee674321ee009300edd58e7aed764756ed713906ed212580ed0f088decc7eea3eca813a7ebcac29ceb9c2fabeb9b2755eb94e274eb8a10a6eb7562b0eb592440eb45d43ceac8b079ea826eb1ea194400e9cb11e2e97a0b6ce979a693e9618a33e923d34be843b3b4e840f943e84005afe82d3686e81381bae76739f1e764c970e75f9f11e7553784e71a0d54e6f9fab9e6c6fe6ce69e4c67e6909ea8e5cd338ee5860583e56c0040e54fb92de5474a52e501544de46dbf75e45a9cffe450b5a5e44841aae4166866e4124a1be3dd34a0
  | 6, 21 => 0xfa15594bf9e1699ef99bc19ff995537ff988df26f97ce26ff97b6ea8f9568e32f9357115f8f5cfb0f8a2ab2ef89ff5dff89b023df87808b9f86939e6f854595ef819e2b5f7df0aabf7de7906f7149160f6e8d17df6dc9e8bf6d2b8d7f628d736f61fdaa4f6033d37f5da45a0f58ca352f5737ddcf534f3caf4d70380f4cffbc8f476c360f4602323f45b16b9f44c5918f44472d1f4159e0af3af6b7bf3986d10f3632939f34d1cd1f33acb77f32eea93f3212db6f30c5ff5f2d50a36f2bcc7f6f2b404c9f2887737f265f440f2342139f21144c0f1ff69f1f1c8629af1a6cd18f17d379af15c8583f0f94e5ef0c6d9e3f0c4de1af0829cb4f076769df06a5848
  | 6, 22 => 0xfff76adbff9fede2ff846409ff5ab438ff213d34fed69291fec15492fe4c8ae2fe48fe78fe2955f0fe210577fe1ec30bfdf65e67fdcaeb24fd055018fcfec1c4fcb97c09fcb33728fc51ff74fc48b4fcfc31afe5fc2312b7fc188430fc13de17fc0f4f11fc0c0287fc02eb07fbf5c91dfbb43477fbad4184fba89bf2fb98aa9efb30ddfefb1dd62ffb1870a3faf203f1faec5b11fac857f6faa0f1cafa9bc0fafa2b342bfa281e9bfa18661d
  | 7, 0 => 0x71542fc06fc9d1906eeba9206ea94d206e967d806bb5a1a06b726d506b1d28606abf3b4067f5423067a710506767f990672453106509fbd05ae41d0059d931f0588a65a0571323d054d7f99053b580f04df5bf104b8df73048a7b490481eea3045dd128045bb6ee04572b0d041f85220412892803e5633f03ccf343039086ce037cca6e036dd0ce03600ffb035a89b9034b3078032ee7760310e3ae02fedb6702d3392402d27b6e02a7b4b802a02b560274ed2c025c02d30258e7e202340026022ad7e00204f04301a652eb019d90a6019cecef018816fe015b33b50135f8eb0108e5b400e8f12500e587b8009ef0930097226f00776e2800618277002e01eb
  | 7, 1 => 0xec245a40eb7a5e40e68e1d60e326eb00e2ce24f0e2313ce0e1a86fa0deb0dd90db1ca2e0d96701f0d9467da0d6d0fc20d63b7440d3ac2470d38a36b0d1520460cfa64f70cb1a89a0ca4dc8e0c5dafb40c4940b50c352ad50c319ff90c2b01560c0ace360c0824ce0bf2ee4d0bcdd53e0bcce8d10bc7aa0c0b8e3bd40b25a32f0b21762a0b122d8a0b0d54050b00fc670afbc18e0ade8d910acbec790a3c32b10a3808730a0b8f290a0298da09efadae09b48c5a098fad6709897f46096bda97096a0ffc094b3c8b093243480910fda808dff9df08dc7c7b0889e8f90816d8510811de8c07fa6f4d07f9e63907ba581707a0e13d0773d4c00745ba6307347ee8
  | 7, 2 => 0x164e8b7f164d52da1639d67e1608085115de48a415ca007815b3ec9015a986b5156e74fb150343e514fc094c14f41e6a14b2edb714a7b92914a12c09148916911467af201454b40113a5843a1379219c136d45ab136a32521369e6bc13618dde135b2063131f7df1131f27fc13117a5812ff721112f6189b12e92e8112d0375912a6cce1126ed9b2123cfacb1228b4f2120445b511eecd7211eb33aa119d83991191f01d1188c0e2117f196c117c2bc91176a1c911757fac11397f41112ef08910f199e710e6535d10aae5c7105ac2b11034d575102e98950ff3de390fcaeb580fa5640d0f9f78de0f6d23080f5d88ad0f33c4860f1d0f820f03898e0ec8dbcb
  | 7, 3 => 0x1d3340931d1f62211cd5774a1cc2282d1c90ab901c7775bd1c58cefe1c3d8c5a1c16b4141c08bb781bfce2451bf866621be566f21ba88bb11b5019091b26598b1b199db51acc83231ab702c01aae4d2d1a8a71081a8610321a5b3fa91a3086bf1a258fe919f7eae719c2c6fa19b822af1997b5d21985a350197be25f19680f2919601362193e208f192d26ab191742be18fac2b118f60d5318f5e3de18edc8f618dfd7d518ad37c6187f0fd81877a0d6184b45c51828911a17f9ad8717f790f217d2d85017ce37ae179367c8174ab29e17488ca61743ea941738daf81715d9a6170f767d16eb239f16e14ddd169a56c716942ac61678f51d165a931d1652c794
  | 7, 4 => 0x2586011c2582aca3252d766f2528411e2503da8f24fc0c6b24f6553e24f4b51424d6385b24d60b2b24d27e1924a1c2b3245c44e42447a768241a274d2400c39223d96bee23c2653923bf0d8a23886223236798cf2361e4f02347393922e00f9a22b3fd14229f7f1322957b63227ec12e227e38402278c2022268518c22294b9c21a4c6a7219c046221294e6320f34e9520de3c4c20ab714b2078aa3a1fed371c1fdc0d9f1fccafb91fc4848a1fac8af01f8222ea1f7a36b11f5829d61f50f2f71f45c32c1f397a6b1f345b301f2574a61efe0bc01eee01f31ee61cc01e9b5fa41e76d5dc1e46539a1e0b15881dd45e7b1dc421431db90d3c1d715cbb1d356e89
  | 7, 5 => 0x2cc277712c5c23702c166f692c0941f22c0645762bf70fec2be4680c2b8c8a472b7c1d292b619db52b5c5b432b5832302b3a5b422b1e192d2b121c012b0355bf2ae43e1f2ac1f0502ab7cd082a8114db2a7d035e2a6f86fe2a64d6682a0a02e52a072e262a06110729f55d0729f52f6329ecd1b829cf9f7829bdcbbf29ad0136298639fa29570d8629351be12922a0cb28cc44c128a8d7e1288819762886b73b287e0699285bb2f5281a8c0b280d43a127f314dc27adbe6d27621c942755802127538140274b3eed2741bf9a2732f2a4272e6bcd2710669226e31d5326da4a5a26cc139d26c99f4d26adb1c2269aed712665a1bf263a6d28261b5b3b2607f10e
  | 7, 6 => 0x340a3c8833f2c79733e9fd0c33ae8e36339ca6083391043a33779558336bb9673360c6d3335b928f33561a5f3347cfe3333fb7c2333563a633152e8732f7cc1d32bdcc7b3292230632826e463273cb58325c2e49321f7b48320b9c5931e43ac631d1fb8131b8c46931a802773173268d3165859d3135ad3231275b4b3117ffb330f269fd30eac66030c173bb30be0b7c30ae44dc307ab280306e52a92ffbe7302fcd80922f77051d2f7111842f611e1c2f521c1e2f4659d62f2072392edb52ca2ec2a01a2eb912152e6f6c0a2e5d63c32e24a1772df1ca722db9a3e62d87a40e2d841ca72d83ceaf2d7b92f42d6b837e2d2c46482d297a042cfb754b2cd0bd6b
  | 7, 7 => 0x3a5e8bce3a472fa93a1b592c3a06a7b139c76a3239bc61df39b3dc7d3933af11392fcdfd391f1e0a3906b4d538fb8fd338d562d238bfb30d389716f1388d58c638874de53868ecf23848f6903843b1d638236562381b22b538182dee3804b40037e44adb37e35df037cf1c4e378b6ae637787670377828a737767af43766ad2a372d993337157c6e36e9da2b36df348236d7a02536ccaa473689e37e3688eda5366673c7365431f1363bfdcc362a74d535ea576235e115c5358d55eb355274ae354d8b9b3544149235429a7d352c52cc34f2e73e34d0c36334cf09bc34abdc4534a4802434996985349860e1343e823b343b04d73422d848342174ef3413ca8d
  | 7, 8 => 0x43232af7431065df42d2c4ba42c688bc42b270d042773c4f423620ce41f8df2341e3804641d77d7941d731a341985eda4150c317413caa754125757c412226cb40ea3f904061cc414052a6c6404cce193fffb4653f9c45c83f979fd73f8096a63f4436e83f0636b93ec9ff3d3ebc2a8e3e7371593dba7ca43da97d5c3d873d4e3d7411403d5af74f3d2cdcf23d2a10ae3d2216653cf1e6c23cf16d4c3ce3502d3cda57503cd17c3d3c79c48d3c56dbfb3c241b0a3bec1c603be25dd13bdce1443ba31a393b90129a3b6993dd3b62aa1d3b4df0a63b2a5e623b22fe0d3b1af2463b13b6393b1156913b0958f53b0135d93ac3df373a924ce23a7d2b173a637530
  | 7, 9 => 0x496d4ae5495154e1494eee9649233847492308b4491d751c4917959848f85deb489f55074898d139487c222a485a481d485808ec484f5e014823eb86481f917a480fd78147f4093c47d5f00147b00864479beaad478b528c47829047476da1ff4766269e4764c2c54728a7ec4724e11a472375104716131846fb81d546e3ab2a46dc8edc46d8be1646c32fd946a68bd74649bb0d46438f2b4630366b4622075a460d9ca545e8f96445d517324569b6334563be094544ab3c4532a8e844f3274f44e42bac44d4ac1744d0f1d544a9683344838096447d133e447ab3c44469324344500465443d8ae044189b0943d8584b43c1986143950c4a4375dac44356194e
  | 7, 10 => 0x508be4125089445a508848915073eea750548bf6503f13b24ff08eca4facca034f7578d94f4e1a414f44cd924efa866e4ed94bcb4ed4eb854ec91afe4ea5c1954ea5ac044ea3ed1d4e8caeec4e7408034e6207364e42658c4e1285704e0e72344e074be44de2f5b84de0d0164dc49f5c4da80f924d9152da4d51d2224d197e894cf270744cd8acc04ccf31274caa65bb4ca4ab114ca2b2264c99a52c4c8109bc4c76823a4c69242f4c12a8694b94a2d34b90a9444b770bf74b6ac1a74b6212294b2bd0604b285b424ad88e374ad2fcad4aa5a7154aa44b884a45679f4a43b6a54a2fd6ff4a21d9a54a121bf34a0a6c084a084a5449eb457449ba1ef2496eee08
  | 7, 11 => 0x573cef7f5734705057344c9656e3462056d613e15694bcc15674a4365628f99d5628e97c5616d40055fe2beb55ed9ebb55db874255afda8f55a41e015582290e556b9606556499635562347f5547902354f08e4754ee0c6354a745455495864054828233546806ba545df86b54123e4953e53f9753dd86d153dc483553d9737653cf1eb253855c3553791467536e168953520f635342f5d052fb721752d80d1852c5053652a047f65286a7ae5242af55522a9bf95225069651f9951651efcdd751d7a55951cc8981518b1123518003bd51682bf8515046e85121bef6511c1c2e510537f45100b11d50df6f1150c343a050b0ff03509e254f50956fbc5090647c
  | 7, 12 => 0x5e74db855e6f3c055e4a17645e33af055e3367645e214bdb5e0e9ba85e08f0c15dc987855da08dde5d641ff35d5e355c5d1a15335cf4d19b5ce773d75cc813555c8a6c6a5c4863c55c401e005c0d65a25bfd6a9b5bd0e3475bbf867e5bb2a0455baf00195b8e86565b3ec92e5b0a384d5b03d32b5b0341435a4367735a4097f95a21302d59aa823c596f84b2595e213d5952454c594ff2ea5934fc79593222cd5924616e5910135258f8643758d94e2758958aad5893a7fe5892feb0588bcc82588acea4588802605876b3cf584aee3357fd9b5b57d3cd1357d0f26a57b8b9d757a82ad0579ea3ef579c1b515798f5b7579840145791b18e578be936576eb621
  | 7, 13 => 0x6608ecf965fd636565b2c29b65771b82657539fc6567228b65458363653a16366533f7fc652035f665189be26512871664deb8b264a7dbef6488e8796456dc306438de8863ebe12263dd075963c9aaec63af123363a920e463a2b993639b41d76352a60d630d409b6293ca54627404ca6240780761f8c03661f0648161e6531c61914873618e63a06150ad3e614fd95e612b103d60ed404460dd09d460be7b1a60b827fe60ac585f60a29cee6066a958605bce5960546bb660277088602380a06018db225ffc9d1f5ff125745fe795ff5fb680c75fb2daa25f9ab9845f87e7855f83a0885f7a3fc15f562ce15ef7d2fc5ec01ea55eab01615e998d5f5e787235
  | 7, 14 => 0x6e1864946e1290706e10f92c6e0f18716dfa406c6df11bfa6d9086186d032a9a6cf0e4306cbf49fb6c5bbb586c390a986bd179f16baf96c36bab92546ba2f0366b8f1d006b8936416b5bbbd86b20a2a96ae8a9b56ad223b36acc0aee6ac7ced96abb37fc6ab77dba6aa2bf446a8f95b96a7795d16a767dda6a578bfe6a5768d26a42b62269ff26ee69e7b85569d384ab69d1f9b569cea02f69bee4306973129b696d61c4695eb7e769564f37693d3cee68fbbdfd689c448d688e6fde6864bc33685e3b7b6843d321683394b667f264f667e48ac067d6103f67d463bd67c52f3d66ee9af666e684f366bd07f3668ac46f6689c512667cddf266486a426629ad3e
  | 7, 15 => 0x75a291bd757a55fd7566e823755e1645755c04be75538ec175319e587530627b752b597774ee2e5674d416ab74cd76647493249a747bfd7874667a767451cde77445805073f37a0b73bf068673bd8ac473a9b78e73a08f13739eb800736e5fdd73272ea77321f8e572e9dae872e118a372d27f2272b5bd0c72847486724e677a721876067207c1ef7194a896718deda1715e1fcb714ebaa4714c4bdb70f7266a70955ca3706315a47058a1c7700ba02a6fe286056fd1d1596fcad7dd6fc8c0446fc1c6256faee6616fae8cc16f7c1ed46f7aa6206f48ec966f469fd36f17c5df6ea957856ea6f1676ea337256e9628ca6e91edbf6e8bf0156e6f5ae16e500f81
  | 7, 16 => 0x7c7e6e507c6c58367c6acb837c5d5bca7c2ab1ba7c1eee3a7bfd5fe57bf69b8a7be0b5c77bcf57037bcc30807bbe3b2b7b9936927b7c92507b538db47b50d8c27b4f17267af404467aed19b07abe34c47abbcea67ab814647aab06097a8344537a74a95e7a640cda7a4fe6d07a3bcf177a2105e079f8ca2e79c71e7b79bf7ada79b3de8b79acc4927999d23b7999933d7975047e796df86e79587b997949bcc1790d6ae578dcce9878d4bbd878a4ec66789fd840787806e578772845785ef43c77d910c177caa2d577ca71f777b53b0877795b35775487bb76e69b2576e194e676b7d70276a17677769ea58476585c797652bd1c763efc98761b365b760051eb
  | 7, 17 => 0x83efe2e083ea54de83bf9d3083821e1a83782aca8370398c836cbc2e8332556f830adab882fb090282f8065182c1dbc282b653b6827200088267cffd81d2862981b94a2d81ac372f81ab8bad819c2a7d818aff27816a8564815692af80ebb4008099d8018052df728046e986802ad934800676ef8005cda17ffc66087ffb2ecc7fd268037fccacf07fc455087f9664af7f8e61347f8d28227f66f00a7f1f214d7f1e582a7f19d5737f18aeb27f057d277ef646b87eb097bf7e868d777e835d8c7e7c16927e6ea0617e6e72bd7e67cb907e04413e7de33e517dbfefbc7dafcc217da137b17d4e56337d3b417d7d221b3b7d02776c7cbfe0a57cbc9fc67cadb4a9
  | 7, 18 => 0x89f8cd1789f57f3289f44e1889cee26f89bd57ec89aee6a38976929a896cfed4895db634891dc37e891cfb2f8906e48e88fa31b988d76a3488cd939888c8994f88b1146f88aeeafe889f0c28889ab849889367f88890c36588837fe28868645688606b0a8857cb95885717d388002bd387e2d83f87bdc56e874d6d9a873d1db0872f6ba38720d8a0870d887586f8b45086ed0eb286e13f2286bcd8c886b4c6ac869fd634865d7e208632ed9685c7b80785c711aa85b6d0dd8590941385816a99858145698544fe248543fbe3853f12f5853363298526004e84f849eb84f30d5084d26ad384bca99984b4421184b0cda884a323a5842cfd81840d5f388401a2aa
  | 7, 19 => 0x8fe047ec8fbff93f8f8f491b8f8620448f7e52208f4960d28f31dc078f264c9a8f21ba9d8f07a9408eeae1328ede53c98ece20d58eccc0c28ea37ee88e9bd77f8e95a76a8e949c868e871d938e802aa08e7cad3c8e7933f28e6b93ba8e4cd1dd8e4ca2518e2d1fd78e244ec88e0b23d88de9a22b8dd8f0db8dbb39338dbaefa28da911578d9e4cf58d8f4d5f8d6538148d6288008d62679c8d624c058d1464758d105a4b8d0910be8d0058b08cc5bdd18c818bf68c4bc2088bfb7e1f8bfa1b668bcfedad8bbd00738ba199078b8838768b694b9d8b49570e8b48993a8b0326d88a8e67d48a6552db8a5f6aff8a415fe48a28b0a88a17ac978a0699458a05e076
  | 7, 20 => 0x97c8e5b3979558689784bc5f977e165c9775862f973e20059735468996cec7eb96a6ffae96a29ead966b7936964156e496333bf89619c0589616061695f27fed95af30a295a5dfdb95963b489585719b9581dc13956683d4955daf4a9532f79c952f9bc6951d6c8c9504e8a194d3f54794cd1d6094cbea20949c055d9449db21942daa4093f0135093ea076293bf6cb1934a1df3932ac96893156a6f92f4d06192d77015929c4b019288e5fb9272fd939244f2a49220170d921fa29c9203e15291dde3c991a8558f917bedc69175a8e5915c9387914abf9791208bbd910b26b990e0ac4f90cc3ae190c5aae790c1d941906d4561906c1d3a9010fc2a90035ae5
  | 7, 21 => 0x9dd987859dd13af89dc831f09dbf4f529d9eb4a69d97c1b39d832acd9d73464c9d4348199d1898619d01b6ab9cdf8bd19cbac1ab9c91585d9c56b9d69c534a499c50dfdd9c3e0a9c9c3a87889c2fb1f39c1925de9c0fb6ff9bfbd3a19bf490b69bde061f9bda073f9b99e52a9b891da29b6ff28f9b6aeacb9b6154919b3059b59b1fcf319aed37239ad69c0e9aaed9bd9aa979c59a9bfad29a8536569a79fa929a4fee099a4e5a8c9a4d065b9a415cca9a25057199f7437799e9557799cc52af99bdee96999b0594997ff1b699325bfb99158c8598d1f4d798c947bf9878ebe698693da8983f192a9834e83e9823f082981dd25798058d5f97cd75ab97cb70b8
  | 7, 22 => 0xa4a21b03a4482f41a420839aa41c5f7ea40374c2a3f34b30a3d7f1e4a3d50c7ba3d2a0b9a377a8a7a3593dfda33be3b2a3242723a318a1d4a2cf8961a29d6a37a252e41ba22d741aa1f2c33aa1e16a52a1d6dbcba1ab5611a1896263a1870537a1840223a181270fa180be63a16f5cfba15897e5a153992ea128405aa11dee6ba0e650e1a0d9f559a0c54b74a0bc9ea1a0ba8d1aa0b32d7da0aef168a0a46629a08a1c52a089e1d3a083d836a0776875a067b586a03eae8da02aa1c99fcf04379fcedae49fbc48a09fae09439f74d70d9f5ac9349f5484539f51dcee9f3d71c69f25d4119f1d8ee29ef14d789ec23ae29e6c35719e38bfc69e1445689df203b0
  | 7, 23 => 0xaa4d9d05aa3db88baa2ca203a9e11e55a9da9eeea9d94d58a9bcc1d5a9a62915a985da8fa9804178a9344c0aa907f896a8fbc58da8e769faa8c88c08a8b12c14a8a51760a8558b8fa8542dd5a8470a2ca8385a62a82f5db3a824872ca8214fd7a81e3786a81b2822a7fe9f8fa7fc0fc3a7dd3d04a7cb52bda7bc392aa78ba73aa76f34f9a75be841a747a543a73a7872a72ddf5fa7051fb4a7038d6ea6d23fe5a6bae401a6ba0801a69e49f0a68aafb1a6481916a6396b57a622eff4a60decc0a60bb78da5fe32b6a5f7b361a5e16f52a5e12feea5c3b84da58de344a5835951a576533ca5682fd5a557528aa51768a9a509a7d6a4dcd29da4b7c96ea4b1bb1a
  | 7, 24 => 0xb1588674b13ab043b138eb14b103afc4b0dfcdc5b030f32fb02b3d8ab0082207aff870ceafa641c8afa06377af9956faaf89162daf837ba7af683dd1af67e94eaf4ca1cbaf377353aef93d60aee0bd9eaebeb821aea4b023ae82ad2eae81442eae6b8341ae55a1ebae14a1d9ae0aa84dadf4e5b2add76497adcfc4e9adca36b1adbabcccadae3fd3ad1cd57ead13d4faacf5f316ace869deacd26061accd4e52acc8b775acc4318dac6c445eac4a35c4abfcc626abcc46a4ab89b44cab85c29cab61788cab60e860ab314902ab21c2c4ab034c36ab024b1eaadff6d8aad49031aad32c17aac2681caab95a48aa9db08baa9caee6aa77370eaa638de2aa4f92db
  | 7, 25 => 0xba218af3b9cca544b9bfcdc2b96c1877b93fe23cb9377937b91977feb8e89321b8bed246b8aa0e55b8a806dcb88c177bb81bfcedb7e5449fb7ce0de8b7cbe967b7c1d506b79b9d43b7431f6cb7377d64b7314b7cb70202f1b6d2d68fb6cde97eb646950bb5fe92f5b5f7f074b5ecf030b5cdc36fb5adbfe5b5a45397b57921ddb573ad5eb55e1826b537be74b5316b58b530e0f0b51be048b4dd6947b49cc3fab4994de8b47fc135b47b286bb455c2f0b43f24a6b41d78f4b410ed02b35b1cbab34114bdb2fa9166b2cc7709b2c9aac5b29ee314b2949f3fb29209d3b26cfd99b265ad48b255c532b2537ac5b1c31e02b1bcbe73b1b67992b18b32c2b1787c82
  | 7, 26 => 0xc0ad3fa2c09005aac042f01bc0355850c034e671c031dfcec021e8aabfd999aebfd4ff32bfc304d7bfaabf5cbfa47a7bbf8abf1cbf5250afbf04e60dbef0eef8beefc134bee15448bed72df1be9e740bbe9d0ac2be98dd1ebe9856c3be81dad8be72d990be6feb27be6aa271be535032be455178be35f871be2d8987bdd7fb41bdaf7198bd97cacdbd758a18bd424713bd2be40dbd2444c7bd19dbc6bce7afbfbcddff8dbcd43141bcb5ad2fbc66ef82bc44a0afbc3511edbc273bb5bc1cb8a8bc19814fbbf9078cbbedd491bbd31adcbbb9c753bbb7ed4ebb5fc84dbb3ac011bb2ed8d7bb2e414dbb1d04e7baf2d10dbacb737aba76a6bfba6dd968ba49024a
  | 7, 27 => 0xc6e7a5fec6a2074bc6980f3ec689236dc67f6e33c63509d3c623252dc618fccac5d1ec02c5c6d606c5ae568fc5ab8eb7c5a1fadcc54d4b5cc53a0b19c51fe549c51b5d63c50c3dc9c4e6ecd8c4e2ebb0c4dc58fec4988c1fc49030a6c474859cc46b2ddec427d01bc4209fdcc4144266c413a21ac3f3e97ac3c988c7c3b49f10c3abf8bbc395bfe0c3914056c38278dec3806a2dc3643b0dc330c3e6c3229adfc2fafa3ec2f77cdac2d1953dc2d12cbdc293cee5c27a94d4c267ed43c25f28e0c2310ae3c1d7d2afc1ca3310c19c80c3c19b2b03c18242e7c1505bacc13e943cc1388d55c130435bc10e602dc10e4760c10848d4c0d6614dc0d4ce56c0b24df2
  | 7, 28 => 0xcdf29bb7cde52b74cdb16c77cdb00842cdabf6d1cda751cbcda4d454cda2c50fcd86ae3fcd53717bcd515fe7cd2b834dcd1094d1ccef75c7ccd1f86acc9294cecc84d5d5cc4696e2cc43b551cc1125c1cbff66e0cbfc0b4fcb742f19cb36777ecb2bf6b4cb20c785cb1fcdfdcb1448c4cb032035cab30cafca84c866ca24d819ca0ebf73c9fd9282c9e49618c9aae1b2c9a49cd1c9a0430bc99d65fcc9836eb6c94ec4e5c940c14cc8c01035c8b6b3dbc8902fccc870fa66c852a191c83c18f4c836ce1ec830c9f0c7f80681c7c213fbc7c13711c7bb5f8cc7b2c9fcc7b2b658c79194a2c76c2398c75a5bfdc751a4a6c7458b9cc743b616c741d328c731e226
  | 7, 29 => 0xd4006f60d40058b7d3e865a3d3b363a5d3ad9db3d3ab92a8d3a0a3afd329db19d2f62763d2f559ecd2decdf2d2d0ec99d2b9af4ad2aabd72d2983049d288f891d27d78f9d25c1375d241a990d230c841d230c1a9d227d0dfd212992dd2129151d201a303d1ff9cc9d1e93b11d1e3bf41d1d65cd3d1c528aed1adb86dd197f3b3d18e7e7ad13923ffd1143887d106f1c0d0e18a6dd0d410eed0b55726d0a71afbd093f57cd0708f40d054d6ddd0422da8d03b5af9d0357d1bd0060af8cff582a5cfe3018acfe03210cfc2e98acfb833f9cf665d0acf4e75c6cf405070cf1e4444cf0f1ec9ceff13aacef407c5cebc2c68ce55f025ce3c1774ce2e0a8dce131595
  | 7, 30 => 0xdbbc35d5dbb90d6cdbb6610adb8adf7cdb635305db4ac1d2db41f86edb3b3e66db17f73ddaf0ca65daec54fadab835f9da9bcbe2da477606da3f45fada12a9e1da1150e0da03387fd9dfcc8ad9be417ed9b8564fd9965554d989d108d95d76a7d950e417d95092a7d935ecf3d91c66ffd90ec86ed8d68af3d8d2f6bfd88a8b37d854f27ed8388492d7eb936bd7e2e016d7dd70f3d7d40d9bd7d07c6ad78ffe98d78a3b0bd70510fad6e99eddd6e85a5bd6d9c9cad69676ddd61c7e10d5dd667ed5b21a74d56899c0d55d5457d54da247d5458551d504b171d4fad31ad4dec9d4d4d59186d4a57167d4a41c8ed46d6f1cd43d9862d43b1f04d40ed61cd4096c75
  | 7, 31 => 0xe25361dee235df7ee2358c6ae21bffdae1fb8feee1f343d2e1edc763e1ebb5c1e1e207ace1dd3f3de15cbff9e14f30dae1465432e1448323e12eb717e10c4841e0facf50e0f9a729e0e713fce0c54f80e04e04b5dfe8265bdfd9b0c7dfd2cbe4dfc50f11df8a0190df800535df7698e7df681555df30f6fddf305d76df1c9502def2760ddedcd705dec5a67fdea1f402de6d9172de693edede3f993cde3cae1ede2bfd43ddf36f3fddd10273ddb2754cdda35bb9dd9eb390dd963e89dd73fdd4dd651574dd623998dd2a57c9dd184f82dd1501eedce8ee2ddcd10eefdcafc8cadca82bb5dca44cc8dca20690dc856c7fdc6447f8dc5a2452dc39ca8edbc891e1
  | 7, 32 => 0xea83e689ea7f84f2ea2a0f20ea13408be9f961ade9c242c4e997a16ce9931422e983a793e9734b67e94d38a1e91a19d4e90df9f4e90926c4e8c20684e8c0d921e819890ce7faa9dce7bd644fe7a1f404e74746a7e7447a63e7148c63e6b5841be6abead1e68f1ae3e67f1d60e67b58c6e62198e9e5a5602ce56a9e36e565c156e5643624e4ea1fdbe4e688bbe4e56094e4d64d19e4d1b859e4a5dab0e4a1b0b7e46dbf75e4401eb8e4280ed3e4211166e415ca71e3efa998e3c4cc07e3be8726e3aeb5ace3956262e36adcf2e346041ce2fd379ae2f96dfae2f708b2e2f5f096e2c61537e2c48b72e2ab541ce2a1b79ae2a1a7c8e28fd3d8e2816bd9e255463a
  | 7, 33 => 0xf1639062f1576509f142fd2df1307ccdf1246e03f0f072d9f0e84a99f0d876d4f0b82bb8f0b3cae2f09e59e9f0926938f05b68bdf057ae7bf0534a99f0466515f032df26f00f7e28efa398e1ef9f57afef809bdfef5f14f1ef30fb54ef1cb800ef0d9285eeeee89ceeb37ab7eeacca88ee392d76ee1d5a03ee1032aeee0fcbaeee0986cdee031f7ced94751ced6695a8ed57678ced323122ed030936ecf4e02fecd6099eeccad7eeecc1e576ecb85c84ec9715b1ec6faf52ec5380bdec4cda24ec440d0febf9f830ebee8e06ebc62532eb936ecdeb8b7626eb548837eb53165deb4d4423eb218d33eb1ee103eb07534ceb0302d7eae0a57deac7c14ceab21be9
  | 7, 34 => 0xf9c8a867f99a9fd0f9915030f95f3747f943b3d0f93d8ff2f938a25af909bd6ef9014d6bf8d158faf8c26b80f8c03208f8b7ec50f88e71b8f8877bc7f8870778f855edcdf832e117f7e35e31f7846e2cf74e5a71f71fafe4f6c0fd71f6b31f61f6ab6834f6997081f684d3e0f61fdaa4f5fd457df5f73892f5bc21c1f59f415bf55338b3f54ce8eff5467469f51bbca3f503252df4fd1b90f4e20ce4f4d6e3c3f4cca799f49190daf4694b02f45eacc1f40e0cd4f3f9a17af3d240a4f3c5dea7f3aed715f3a17626f39f176bf349943bf33b7e3cf30ff23bf30c5ff5f28689aef24ad04af2367628f211050df20c2838f209136ef1b60de5f17afa05f1763d7b
  | 7, 35 => 0xffef5b28ffeea472ffd86ffcffc7c7e0ffa4cd63ffa21b59ff9fede2ff98faefff97b5a7ff96aaa1ff920441ff846409ff0953a3ff05981efebe1a22fe8667a8fe71171cfe5d80bafe53e248fe1df0adfe1d404bfe13d806fe0945cefdf243f4fddf2910fdc5e1b2fd919212fd8f4a05fd804870fd7fe303fd28d519fd11cdc9fccd712ffc9d965bfc8e6499fc8cd0d8fc7045fcfc15a22dfc05a016fbc427e7fb9dd9a6fb7e630efb7c0f13fb252061fb093c58fb004acbfafc357ffacc2ed9fac37b8dfaa3714cfaa0872dfa5bc6fdfa242447fa230d24f9e1699ef9db0c09
  | 8, 0 => 0x1d6150f01d5335221d0dc38c1ca951811be34a5d1b4d3f551aff720d1a8610321a64ae881a258fe91908cf1f18eefd5018dfd7d518c12dec188ce574182f2deb16d3935a168aa1d416695b0116146e5d151c1d8c13655972136531fa131f7df110e583f810172fd20ff3de390eb7a5e40e6f364f0d5331ea0d18496c0ce130140cc835e60c985a870c144c070bbdfb110b00fc670acdb5370acd14a00ab47d0c0a8682e50931741d08743952083fd6c2082eedda07fe42930787f53e076883d90746432407395491072ece3306fc9d1906ea94d206a3543f05babcd80588a65a045c266a0419bb56039086ce038a9b9f0308324302ba284d025cd08701b92974
  | 8, 1 => 0x3ee7f0a23d8e844e3d739dd13d5afbe43d3c77a23cf1cf703c9e07e53c7912313bfafa423bc112c23ba9610e3b0135d93a7958593a2aa19239b8e48e392fcdfd38948af4386ffe98383b272637341bcb3727e7be35489a2a352a2743323885a7318c9d67316f6e0031461a103117ffb33115336f302e58b22fafa8e02eb006fc2e556bec2e42e6322df1ca722d33f9752d0a40cb2ce688d82cacef0c2c7270a62c0645762b2d79052ab7cd082a2246d8282627982732f2a4269fb67f2459756a244892012390929223317c97230a1e7521a4c6a7214e8c0c208dd8be20640ac41f45f88c1f257e031ed56a7d1ecf60e01e52c7bc1de052241dd9d3ac1d715cbb
  | 8, 2 => 0x5dd0ddaa5d49daa85d3dfeb75d285faf5d0d2eb25c7785ed5c099a345bbf867e5b9905c75a6b723f5903bea35892feb058297c2e573dc8ce55db8742557a1d6b556af7f0554c4e075485769453dc483552776397525a5ec651bf64285182bcc0516f2ac7510537f4505e21d74ff0798d4e92dc5a4e2e8a344d5aa7734cb10b1a4bfb90ec4bdbdedc4b97dca04b770bf74b6e49b24a4aef8a494e9f8248d0511048be5f66486da4f448491b2c48097d0047f781f8478c1c8247242b20469e2a3b465dff814609b0a345b7ac42448962ae448948104480927d43d1633f438f8170432ff05342c00e46425f2ac441cbf2d740a4db7140171a6d3fe011bb3f7bcc05
  | 8, 3 => 0x7ce1451c7a97eedd79942a167947be29791712e277aabff1778435dd76a1767775d970d375baee1874c6474174c30bd37415fbf573bd8ac47388183c72ace9057296cfd07259957e724c04e87216c93c70ab0366701cf62b6ffe420e6fcd5ef96f3bfb836eb272ec6ea6f1676ea337256daa9d9b6d591b2f6ca0d72b6c84b6206bb5c5966b41219c6b0314376a38e8966952dbf669167c3868fd90c16859732867de9ccc67b899206794da4f6759829e6707e96a66e91b7c64b7f46263fddfdd6399af826358f8d962f1635a62645202623b324261b53a8e6148c04460dd09a260d3977e60d1580f5fbc9cb25f9ab9845f7a3fc15f3622025eeadc2a5dde7a76
  | 8, 4 => 0x96be7f7a95e76ab69561625094f2c3df949e503e949a1429947504949429d14e93c8e8e993b9fda5933fa7149328948792e6c5f891c4aa4691be052b91a6a90d9067685090604b638f8507eb8f0269148e7a213f8dc2da5e8da911578d5d918f8cf552d48cb46a808c737fd38c660fa48c4386c88bb8986c8b8403d48b60a8f0896cfed4893a999187f969cd87db361187730584875c7131860e11c385d609e58560cba684f8c50f83ffa38083df29bd82b4482a828abfd28267cffd825e11d281f8872181a61263817a70208166f3aa8114682b80dc6fe9809f3ad68024707a7fe919507fe3fef07fbb106e7f3479cf7e798a957de483997d68a89f7cf7e8ac
  | 8, 5 => 0xb255c532b20dfb53b1c31e02b119547cb0bf5402b0a11c10b048aadfb02fc370af6e2900ae12d086adbc9a2ead91e280ad6bfae3ad362381ad049abfac90fad9abb70c28ab64a9ecaaca7a0eaac75e20aabdf950aa2524c2a9d812f1a8c88c08a840e5b1a840b80da7c2fbaca6f4608ba6ce54d5a63e9d86a5cf2b97a5a19c53a525d304a52541ada41ffa6aa3403dbea2c40f37a1b6e9d2a140e4c9a12ea253a0ed7313a0b3da36a024cf9d9fe78d0c9f74d70d9f4c9b4d9eb21f6b9e3f26d19e38bfc69dc5bf5b9d914bd69ce6e84e9c0fa9ed9baf65979af766289ad42e4299d4fac399028b6a98d28261986a027797e33e7c97cade5a9762cb6896c32980
  | 8, 6 => 0xd227d0dfd1d0e4dfd19d980dd18e7e7ad12e4a90d10024afd0cd98aed08d2951d0708f40d01bf624cfb3b4a2cf51a8c9cee9adf9cedbed26cd90563ccce0f101caf033bbca050c3ac8efd432c88f3f4fc79a7740c6eaddb1c663b264c5d0f67dc5ce18f1c5b04b6fc52446c0c50964ebc4f21481c47bbf15c44c7708c4209fdcc39033e6c31dcb29c29b8d0fc19b2b03c14bd24ac0514c3bbef2f018be9e2f70be8f1cf9bd8fbf92bd677566bb70237fbb2ed8d7bb24246abb1d04e7b9997950b884d6f6b866e1d6b812f2dcb7ff6527b700d2a3b6e29f9bb5a232fdb4da7167b4d56c28b3d8de95b39e5a20b38f9d3cb31c75bfb2f008ceb2cc7709b26cfd99
  | 8, 7 => 0xf209136ef1f54038f1d8930bf1ca4bd1f1383044f12ca14df0fafdacf05b68bdef579724eeae9e4eedfa156bedc62ecaecf4e02fecf4294bebc455dfeb0ad2a5eaeeebd2ea849342e9a74482e98930bce8ee47eee8c20684e7aa4091e6f418d4e6b044dde6532843e62198e9e5320d9de448ec0fe3743585e36bbea0e31f66aae2bad871e2a929a4e1f4a98ee1ee423de19e2eb7df7698e7df3e3115df1f6cb6df03b0a8deee2598de6f094addfe634cdde57a71dc77dcd8dbff3759dbd7bb68dae2c09ddad5f514da2ac12ed955c0f7d9321f3bd890fd71d7a9a9e7d7808523d6fe3960d6e11357d69676ddd62807fed61c7b14d4195d03d2ce0addd22cdd31
  | 8, 8 => 0xff0527dffe7661defe264b1efe0fddb2fd5b111cfcfc2069fcc79f3cfbe4de7dfb45fd53fb14a8b5fb0b694ffa6a76e4f938a25af7e55ae5f758f38ff615faa1f4db4cdff4a3e523f48a1354f37d2702f376e221f224e6e1
  | 9, 0 => 0xf7629b8cf261849feef68c10e76204e2e5e062f9e1e5382cdb956352d5895178c9b9d25cc6b92d9ec2d4d0bac17b78fdb77b56a7b686afd0a98d55bea17d05419c2bdace972b607f91b0e21c894c85118649cb3d8591cbce826544007a30672770706f8b6d0235a36106611b56dc861b3fe6b3ad12c08d3e00b358a7
  | 10, 0 => 0xeb4dbe4d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000f0f0f0f0f0f0f0f0cc33cc33cc33cc33aabbaabbaabbaabbffffffff00000000ffccccccffcc0000ff0f0f0fff0f0f0faaaaaaaaaaaaaaaa
  | 0, 1 => 0x3333333333333333c3c3c3c3c3c3c3c3ff00ff00ff00ff00cccccccc333333330000ffff0000ffffff000000ff000000cccccccccccc0000aaaaaaaaffffffff
  | 0, 2 => 0xffffffffffff0000ffccccccffccccccff00ff00ff0fff0ff0f0f0f00f0f0f0ff00ff00ff00ff00fcccccccccccccccc00000000ffffffffffff00000000ffff
  | 0, 3 => 0x333333333333ffff00ffffff00ffffffff00ff33ff00ff33cccc3333cccc3333333333333f3ffffffffffffff0f0f0f0f0f0f0f000000000ffff0000ffff0f0f
  | 0, 4 => 0xf0f0f0ff0f0f0f000ff00ff00ff00ffcccccccccccccc00ffff000fffff000f0f0f0f0f0f0f0f0f000f0f0f000f0f0ffff0f0f0fffcf0f0ff000000ffcc0000
  | 0, 5 => 0xcfcfcfcfcfcfcfcffffffffff0f00000ccccccccccccffffff00ff0000ff00ffff000000ffffffffff00ff0fff00ff0ff0f00f0ff0f00f0fccccccccc0c0c0c0
  | 0, 6 => 0xffff0033ffff0033ff00ff00f000f000fff0f0f0fff0f0f00033333300333333ccccccccc0c00000cccccccccccc0c0cffff0000f0f00000ff0c0c0cff0c0c0c
  | 0, 7 => 0xff000000ff0000ffcccccccccfcfcfcfaaaaaaaaaaaaffffff880000ffcc0000aaaabbbbaaaabbbbaaaaaaaaaaffaaffccccccccffffffffaaaaaaaabbbbbbbb
  | 0, 8 => 0x33333333333333ffffff0f0fffff0f0fff0fff0fff0fff0faaaaaaaaafafafafff000000f0000000ffffffffcccc0000ff00ff00ff00ffff00ffffff0033ffff
  | 0, 9 => 0xf0f00000f0f00000ff00ff00ff00cc00ffff000000000000000000000000ffff0000ffff0f0ffffff0c0f0c0f0f0f0f0ff000000ff0f0f0f003333330033ffff
  | 0, 10 => 0xfcfc0000fcfcaaaaaaaaffffaaaaaaaaaaaafafafafaffcfffcf00000000ffff0000cccc0000cccccccc0000000000ff000000ff00000f0f0c0c0f0f0c0c
  | 0, 11 => 0xf0f0f0f0f0f00000fffff0f0fffff0f0ff00fffcff00fffc0f000f000f000f00ffff0000fff00000fffffff0ffffff00fff0fff0fff0fff0f000f000f000f000
  | 0, 12 => 0xffff0000ff00ff00ff000000ffffffff0f0f0f0f0f0f0f0f00000000fff0f0f000000000ffff0033ffff0000ffff3333ffff0000fffffffffffff0f0
  | 0, 13 => 0xffff3333ffff33330000000000ff00fff0f0c0c0f0f00000ff00f000ff00f000c0c0c0c0f0f0f0f0ffffffffffccffccff00ff0000000000cccccccccc00cc00
  | 0, 14 => 0x33333333ff33ff33ffcc0000ffcc0000ff00fffff000f0f0ffff0000ffffffffffcc0000ffff000000ff00ff00ff0000fffff0f0ffff00003333333330303030
  | 0, 15 => 0xf0f0f0fffffffffff00cc00ff00cc00ffff0000fcfc0000aaaabbbb00000000fffc0000fffc0000aa88aa88ffccffccffc0c0c0ffc0c0c0fcfcfcfcfcfcfcfc
  | 1, 0 => 0xff00ff00f000f000ff00f000ff0000fff00000fff00000cc00cc00cc00cc000033003300330033ffccffccffccffccff00ff33ff00ff00ffff0c0cffff0c0c
  | 1, 1 => 0xcccccccccccccfcfff00fff0ff00fff0ff000c00ff000c00aaaabbbbaaaaaaaaccccccccccccc0c0fcfc0000fcfc0000c0c0c0c0c0c0c0c0aafaaafaaaaaaaaa
  | 1, 2 => 0xcccc0000ffffffffff00ff00ff00f000ffffcfcf00000000fffffffffff0fff0fff0fff000000000ffffff0fffffff0ff3f3f3f3f0f0f0f0fff00000ffff0000
  | 1, 3 => 0xff00ff00fc00fc00ffffffffff000000ff0cff0cff0cff0cff0c0000ff0c0000ffffffffffccccccffcccccc000000005555050555550505333333333f3f3f3f
  | 1, 4 => 0xff00ffccff00ffccfffff0f000000000f0c0f0c000000000aaaafafaaaaafafa0cff0cff0cff0cffff000000ff00ff00f300f300f000f000fffffffffcfcfcfc
  | 1, 5 => 0xffffccccffff0000ff00ffffff00ffffff00ff0fff00ffffff00ff00ff0fffffff000000ff00ffffccccccccffccffccccccccccccccfcfc000000000f0f0f0f
  | 1, 6 => 0xff00ff3fff00ff3f00ff00f000ff00f0fa00fa00ff00ff00aabbbbbbaabbbbbb0000000033333333fffffffffff0f0f0ff00ff00ffffffffaaaababaaaaababa
  | 1, 7 => 0xc0c0c0c0c0c0c0caaaa0000ffff0000ff00cc00ff00ff00ff00fc00ff00fc000000ff000000ffffffffccccffffcccccccc0000cccc0000ffccccccf0c0c0c0
  | 1, 8 => 0xccc0c0c0ccc0c0c0f0f0f0f0f000f000aaaaaaaaeeeeeeeeff333333ff333333ffff0000ffcc00000000f0f00000f0f0ff00ffffff00ff003333333333330000
  | 1, 9 => 0xffffffffcccccccc0000cccc0000ccccff00ffffff00ffccaaaaaabbaaaaaabbccccccccccc0ccc003030303030303030c0c0c0c0f0f0f0ffffcfcfcfffcfcfc
  | 1, 10 => 0xaaaaaaaaaaaaafaff0f0f0f0ffffffffffff0f0fffff0000fffffcfcfffffcfcccccc0c0ccccc0c0aabbaabbfffffffffff0fff0fff0ff000000fff00000fff0
  | 1, 11 => 0xfcfcfcfcfcfc000000ff00fc00ff00fcf0f00000ffffffffaaaaaaaafffafffaf0f000000000000000000f0f0000fffffff0f0f0fff000000000ffcc0000ffcc
  | 1, 12 => 0xff000000ff00ffff00ff0030003000cc0ccc0ccc0ccc0caafaaafaaafaaafaffff3030ffff3030ff000f00ff000f00fafa0000ffff0000000f000f000f000f
  | 1, 13 => 0xf3f30000f0f00000ccccc0c0cccc0000ff00ff30ff00ff30aaaaababaaaaababff00ff00ff00ff3300000000ccccccccffff00ffffff000000000000f0f0f0f0
  | 1, 14 => 0xff88ff88ffccffcccccc0000ffff000000000000ff00ff00ffffccccffffcc0000ff00cc00ff00ccff00ffffff00fff0ffffffffffffff00aaaafafaaaaaaaaa
  | 1, 15 => 0xff00cc00ff000000ff000000ffff0000ff00f0f0ff00f0f0ffffffffffffccccf0c0c0c0f0c0c0c0aabbaabbaaaaaaaafafafafaffffffffa0a0a0a0f0f0f0f0
  | 2, 0 => 0xaaaaaaaaffaaffaaffc00000ffc0000000ff000f00ff000fff00c000ff00c00000000f0f00000f0faaaaaaaafefefefeaabbaabbbbbbbbbbccccccccccc0c0c0
  | 2, 1 => 0xcccc0c0ccccc0c0cffffccccf0f0c0c0ffccffccffccff00aaaaaaaaccccccccaaaafafa00000000ffccffcc00000000ff00cf00ff00cf00f0f0c0c0f0f0c0c0
  | 2, 2 => 0xff000000ff00cc000000ffff0000f0f00000333300003333fcfcfcfc00000000ff00f000ff000000ffffffffff00ff00ffffff00ffffff00ccccccccfcccfccc
  | 2, 3 => 0xff00fff0ff00ff00ff000000fff00000ff00aa00ff00ff00aaaaaaaafafaaaaa5555555511111111ffff0303ffff0303fffff0f0fffff000ff00ff00ffccffcc
  | 2, 4 => 0xaaabaaabaaabaaabff33ff33ff33ff33ffffffff0000cccc00ff00ff0fff0fff0f0c0f0c0f0c0f0c00f300f300f300f3f0f0f0f0f0f0f000f0f0fffff0f0f0f0
  | 2, 5 => 0xfcfcccccf0f00000f0f00000ffff0000ffffaaaaffffffffffccffccffcc00000c0cffff0c0cffffcccccccccccfcccffff0fff0fff00000ffff0000ffff0303
  | 2, 6 => 0xccccccccfcfcfcfc00ff00ff00330033f0f3f0f3f0f0f0f0aabbaabbaaffaaffffffffff303030303333333300000000ffffcccc00000000cfcf0f0fcfcf0f0f
  | 2, 7 => 0xff00ffccffccffaaaaaaaaababababc0c0c0c0ffffffff00000000f0f00000aaaaaaaabfbfbfbfc8c8c8c8ccccccccfcfcfcfcfcfcf0f0eeee0000ffff0000
  | 2, 8 => 0xffffffff000030303f3f3f3f0f0f0f0fffffffff0000f0f00000ffff000000000000f3f30000f3f3ffffffffffff0f0fffff003fffff003f00000000ffccffcc
  | 2, 9 => 0xf0f0f0f0c0c0c0c0ffff0000ffff000f0f0f0f0f0f0fffffaaaaaaaaffffeeeeee00ee00ff00ff00ff00ff0fff00ff0000ff00ff00ff00f0aabbaabb00000000
  | 2, 10 => 0xaafaaafa00000000cccccccc00c000c0fff0fff0ff00ff00f000f00000000000aaaabbbbffffffff00ffffff00ff0000aaaaaaaafffffafaffffffff00300030
  | 2, 11 => 0xff003300ff0000003333333333303330eeeeeeee000000000000ffff0000fcfcffff0000ffff0033e0e0e0e0f0f0f0f0ff000f00ff000000ff00ff00ff00ff0f
  | 2, 12 => 0xffccccccffc0c0c0ff00ff03ff00ff03ffcf0000ffcf00003333333300330033ff000000ff000f00000000000000f0f00f0f00000f0f0000fafafafa00000000
  | 2, 13 => 0xff000000ff00f0003333000033330000ffff0000ffff3333ff00ff33ff00ffffff00ff0fff0fff0f30303030303030305505550555055505000000000000cccc
  | 2, 14 => 0x5555555505050505ff00ff00cc00cc000000ffff0000ffcc000033330000ffffffaa0000ffff0000ccccccccccccccffffaaffaaffffffffaa00aa00ff00ff00
  | 2, 15 => 0xaabaaabaaabaaabaaaaaaaaaaaafaaaffffcfffcfffcfffcccc0ccc0ccc0ccc0eeeeeeeeffffffff88888888cccccccc3333333333333300aaaaaaaaffeeffee
  | 3, 0 => 0xaaaaaaaaf0f0f0f0aaaaaaaafaaafaaaf0f0c0c000000000f0f0c0c0f0f0f0f000ff00ff00fc00fcff000000ffccccccaaaaaaaaaaaabbbbcc00cc00cccccccc
  | 3, 1 => 0xfffffff0ffff0000aaaaaaaaaaaafafa3333333333333030fffffcfcffff0000cfcf0000cfcf0000aaaaaaaabbbbffffffffffccffff00003333333330300000
  | 3, 2 => 0xaaaaaaaaaafaaafaaaaaaaaababababaffffffff00f000f000ff00ff00000000aaaa8888ffffccccaaaaaaaaaafffffffcfcfcfcccccccccc0c0c0c000000000
  | 3, 3 => 0xffccffccf0c0f0c0f0c0f0c0f0c0f0c0cc00cc00fffffffff0fff0fff0f0f0f000f000f000f000f0aaaabbbbbbbbbbbbf0f0f3f3f0f0f0f0ffff000fffff0000
  | 3, 4 => 0xff003333ff003333f0f0f0f0c0c00000ffff00f0ffff0000aaaaaaaaaaaaaaffffff0030ffff0030cccccccccfcfffffaaaaaaaabbffbbffaaaaaaaaaabbaabb
  | 3, 5 => 0xff00c000ff00c0ff003000ff00300000ff00ff00ff00cc0000fffc0000fffcffff000fffff0f0f00ff00cc00ff0000ff00f000ff00ff00ff000f0fff000f0f
  | 3, 6 => 0xff003300ff003300000000000000ff0000ffff0000ccccffff0003ffff0003000000000f0fffffaaaabbbbaaaaffff0000ffff0000fff0ff00ff00ff03ff03
  | 3, 7 => 0xaaaaaaaaafffafffff00ff00ff00fff0cc00cc00ff00ff00000000003333ffffaaaaaaaaafaffffffcfcf0f0cccc0000ffffffccffffff00ff00ff00ff000f00
  | 3, 8 => 0xfcfcf0f000000000ffccffccff00ff00fcfcccccfcfcccccfffffffff0c0f0c00000ffc00000ffc000ffffff00f0f0f0ffffffff33330000fc00fc00fc00fc00
  | 3, 9 => 0xfffcfffcff00ff00ffffffccffffffccffffc0c000000000cfcfcfcf00000000fffffcfcccccccccfffff0f0ccccc0c0ffc0ffc0ffc0ffc0f0f3f0f3f0f3f0f3
  | 3, 10 => 0xf0f0f0f0c000c000ccccfcfcccccfcfcff00ff00fff0fff0cfcfcfcfcccccccc0f0f0f0f0f0f0000ffffff00fffffffffffcfffcfcfcfcfcfffffffffcccfccc
  | 3, 11 => 0xfcfcfcfcf0f0f0f0cf0fcf0fcf0fcf0ffcf0fcf00000000000000000ffffccccfcccfcccfcccfcccfffffff0fffffff000fc00fc00fc00fccfcfcccccfcfcccc
  | 3, 12 => 0xffffffffc0c0c0c0fffffcfc00000000ffffffffcfcfcfcf3330333033303330ffffffff0c0c0c0cffffc0c0c0c0c0c0fcccfcccf000f000ffccffccffffffff
  | 3, 13 => 0xffffffff0f000f00ff00ff00ff33ff33ffffffffff0fff0fffccccccff000000ffcfffcfffcfffcffffffffff000f000fcfcfcfcfcfcccccffff0f0f0f0f0f0f
  | 3, 14 => 0xfffff0f0f0f0f0f0fffffff000000000fffffffffffffcfccccc0000cccccccc0000000000003333fffffffffcfcccccfffcfffcfff0fff03300330033003300
  | 3, 15 => 0xffffccccccccccccffffffffcc00cc000000000003030303f0f0f0f0f0fff0fffffffffffffcfffc00003333ffffffff3000300030003000f0f0f0f0f0c0f0c0
  | 4, 0 => 0xc0c0c0c0ccccccccfcccfccc0000000000000f0f00000000cfcfcfcf0f0f0f0f0000000000ffffffffff00000f0f0000000f000fffffffffcccccccc0c0c0c0c
  | 4, 1 => 0xf0f0f0f0f3f3f3f3ffffffff00330033ff30ff30ff30ff30ff00ff000f000f00ffffcfcfffffcfcf000000003f3f3f3ff0f0f0f0f00000000000000000000f0f
  | 4, 2 => 0xf0f0f0f0f000f0000000000fff0fff0ffffffff030303030f0f0f0f0fff0ffff0c0f0c0c0c0c0c00003000300030003fcfcf0f0fcfcf0f0ccccffffcccccccc
  | 4, 3 => 0xff0fff0f0f0f0f0fffffccccffffffffffc0ffc0c0c0c0c00333033303330333303000003030000003030303ffffffffccfcccfcccfcccfc0f0f3f3f0f0f3f3f
  | 4, 4 => 0x330033333333330000303000003030cfcccfcccfcccfccff03ff03ff03ff0300000000f000f000cf00cf00cf00cf000000000030303030ffffc0c0ffffc0c0
  | 4, 5 => 0xffffffff00003333f0fcf0fcf0fcf0fcffff0f0f00000000fff0fff0f0f0f0f0ff0fff0fff00ff00fcf0fcf0fcf0fcf0cfcfcfcfffffffffffccf0c0ffccf0c0
  | 4, 6 => 0xfffffff0ff00ff00ccffccffccccccccffffffffffffc0c0fffcfffcffccffccfcf0fcf0cc00cc00ffccffccccccccccff0fff0f000000000000333333333333
  | 4, 7 => 0x33ff33ff00f000f00000000000000000000f000f00330033ffffffff00300030003000300f0f0f0f0c0c0c0cffffffff0f0f0000fff0f0f0ff000000
  | 4, 8 => 0xfff0ffffffffffffcf0fcf0ffff0000ffffccccffffffffffffffccffffffccff00ff0000cc00cc00cc00ccf000f000ffffffff0303333303033333
  | 4, 9 => 0xffffffcc000000000000000f0000000ffffffffff0f0c0c00303030333333333fff0fff0ffc0ffc0f0f00000f0f0f0f0ccccccccccffccfff3f3f0f0f3f3f0f0
  | 4, 10 => 0x3030f0f03030f0f3030303000000000fffcfffcf0f0f0f0fff0fff0ccc0ccc000000000fcfcfcfc030303030f0f0f0fffff0000ffff00ff0000000000f000f0
  | 4, 11 => 0x3300000033000f000f0f0f0f0f030f030f030f030f00003f3f00003f3ffffffffffcfcf0f00000f0f00000000000000000fffff0f0f0c0f0c0f000f000
  | 4, 12 => 0xff00ff00cc00ccffffffff00000f0ffffffcfcf0f0f0f0ffffffffffc0ffc0f0f0f0f0f0f0ffff0033003300ff00fffcfccccc00000000ccccccccffffcccc
  | 4, 13 => 0x3333303033333030f0f0f0c0f0f0f0c0fffff0f0fffffffffffffcfcfcfcfcfcfffffcfcfffff0f0fcfcfcfcfffffffff000f000ff00ff00fffff0f0ff00f000
  | 4, 14 => 0xf000f000f0f0f0f0ffff0000fffff0f0ff33ff33ff00ff00fffcfffcccccccccf0f0f0f0fff0fff0fffffffffffffff000000f0f0f0f0f0f0033003300000000
  | 4, 15 => 0xf0f0fcfcf0f0fcfc0303030300000000f0f0f0f0fffff0f00f0f0f0f3f3f3f3fffffffc0ffffffc0ffff0f0fffffffff0000030300000303fffffffcfffffffc
  | 5, 0 => 0xffffccccff00cc00f0f0f0f0fcfcfcfcff0fff0ffffffffffff0fff0ffffffff000f000f00ff00fffff0ffc0fff0ffc03333333333003300ffffffff00cc00cc
  | 5, 1 => 0xf000f00000000f0f0f0f0f0f0c0c000000f0fffffffff0000333300000000ffffffff33003300fff0ccc0fff0ccc0003f003f003f003ff0f0f3f3f0f0f3f3
  | 5, 2 => 0x330033f0f0c0c0c0c0c0c0fcfcfcfcfcccfcccffffffff000f000fffc0ffc0000000000f3f0f3f0f3f0f3ffffff0f0ffffc0c0cccccccccc000000
  | 5, 3 => 0xcccccfcfcccccfcffffcfffc00000000cccfcccfcccfcccffffffcfcffffccccfcfcfcfcfc00fc00f3f0f3f0f3f0f3f0fffff0c0fffff0c0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc02004004
  | 5, 0, 0 => 0x1c0d038000454210801200011503406070000454030180007c1e500c1d0181c001403028060001b50680a064090014180341404800505c03058010014070541404800501c1304800045410034060000f500c0d0380002d40d0180c0000b500c0a0180902140301c06014045
  | 5, 0, 1 => 0x1c16004000454070340003c2750400d0182d00140a0180007c11501c2c0180003d4070582b01808500c0704c0003d4030240008c1e500c2a0a4120014070341200027501c0d050280014070480009c265028060940004540309013048005080120002304540302809000225
  | 5, 0, 2 => 0x1c360501200140a0240008c1150d40a024000454070281200027500c07004000d140d050120000b500c0a0cc0008d4030801200023500c0a018320014310341200027500c070c02f0014030080a0002350b80a0181202140301c0e00026501c060300009941608006000115
  | 5, 0, 3 => 0x1c0d050120014200181202011501c1404800099406024000781150f00604808045403034060703b500c0a0240008d4070b0060483a5080060e4000454100341200023500c070280e0014070280603000500c070140008d4070340603038500c0a0180007d4030dc06014005
  | 5, 0, 4 => 0x1080a0181202140d0a41200011504041018120014310341404800500c0a018090f54030040a02400500c3c018120214060480010011500c3f01812001407034140f800501c2c0480008d410034060483d501c0d0500003d40a0183300011500c200183900140202806000115
  | 5, 0, 5 => 0xc460584500140d0480009c0b500c350280007d4070341404844500c430180900140a0180900011500c0a0940008d40a0180902011500c0a0c80008d403028060cc00501c0d0300008d4030341c00023500c20018120214070342800027501c0a0501200140701805000115
  | 5, 0, 6 => 0x70d81200027500c0d0a40003d4031181600400500c0a018001214030280600047500c0a0001f08d41003406024005
  | 6, 0, 0 => 0xc070280604855601c540341200023600c07034060100f600c530280614800600c070182800051600c46034120005060280613c0003c11600c071380602400613441018120004c6034060480012c11600c07074060483b60b8030281200023600c070580104800600c310340604808600c070344a04800600c0712406048006
  | 6, 0, 1 => 0x1c0d0641200027600c61028060480060c40a018120001161804d0345f04800600c5e0342904800600c5d018120000b60340003c2302c11605c4d0340604808600c241645804800600c071140003c5c60685b0341904800600c5a0280604800600c071645804808600c0a0181200057600c070341215823600c160080a018006
  | 6, 0, 2 => 0x6807034190f800600c6f0280600034601c690480008c6e601c360480008c11600c0a0186d04800600c461b00604800600c0d0486b0000b61a8071a4061a0006028120002304467600c5b034060000f601c660180900011601c0d018120ec1161940d048001900b60680718c0a04800600c620340604800600c0a01809000116
  | 6, 0, 3 => 0x1c0d01812110116034060a00002c11605c0a0480008c11600c071d4060480061d00d0480008c67601c0d0182d0001160280617c120001161cc0d0181200011601c06048001c811605c03028060001f601c0a0480008811600c07018120e026601c0d0182500011605c350281200011600c710580a0180060680703419000706
  | 6, 0, 4 => 0xc070340604838600c15018120000b600c071b00003c236068071f8190480060687d0341904800600c5e0285f04800600c07034060487c61ec0d0181200011600c240280604800600c07034060487a6000030280602400500c071e40a1e000601c160280008c11601c0d018001dc11600c760345200023601c6601812020116
  | 6, 0, 5 => 0xc070181222026601c2a0181200011600c310180003c26600c310181200087600c07018120008662140d0480008c116068072081921000600c070180500083600c820280602400600c7d034060000f601c060483a09811600c07204060480062000d0480008c11600c461f81200023606831064120002660680d048001fc0b6
  | 6, 0, 6 => 0x2500724c5804800600c460580d01800600c920281200023600c070340604888600c0d244120000b601c0d018120e81162400d0181200011600c070340623c00600c61028060000f601c8e0181200011600c802341200023600c07034060488c600c071b0060a000600c072080621004600c070188b00026600c0a1e08a224006
  | 6, 0, 7 => 0xc0727c1200023627807028060480860683110c1904800600c53028060000f600c070340003c22601c9d0181200011600c072701200023626c072680a01800600c070340604899600c0a0184f04808600c07028060200f600c070340026023600c0d0240008c0b601c0d0181225c08601c96018120001162540703406048006
  | 6, 0, 8 => 0xc3502812024006068a60344f04800600c3110c060000f600c71018120001e600c6f0580a01800606807034a504800601ca20181202011600c0d018a403c0b600c070480008ca3600c07138060000f600c07034060e00f601c360182800011600ca2018120004c600c07244a104800601c0d0180007c11628007034190a0006
  | 6, 0, 9 => 0xcae0000f08c0b600c460281200023600c072b40604800600c310340600070600c310342800023600c31034060f800600c0a0480900023600c072b006048006068070d8120007f605c032ac0604800600c460d40a04800600c07034062a808600c07034062a400600c0d0480808c0b601c0d06428000a8601ca701812000116
  | 6, 0, 10 => 0xc0d2440003c0b600c5e0a84f04800601c660180003c11600c072dc0604800600c070180003cb6601cb501812020116068070341922c00600c07034062d034601c0d018520e0b362c80718c0d04800600c070280604804601c120002307811606831034190000f600c07058b101800600c0703406048b062bc0a01812000116
  | 6, 0, 11 => 0xc070340030023600c07034120f423600c070282f000bf600cae018280000b602806048082f811600c760340003c23601cbd0181200011600c100340604800600c5e02806024006028120002302c11600c072f07822400600c0604800098bb600cba034062e43b600c180d80604800600c072e00a01800601c0d0486b020116
  | 6, 0, 12 => 0x1c0a0181231411600c071640104800600c073200d31c006250071a4c604800600c762c40604800600c07244a10000f600c0d01812000bb601c0a01852000b3600c070181231426601c121ac0009811600c073100a00023600cc30341200023600c070280008c34600c071141200022600c0a0180003cc2600c07304060000f6
  | 6, 0, 13 => 0x180310341904800600c0703406048cc600c07034cb00023600c0a0185f02400600c0702889000ca600c070180900072600c070280600070600c070282800023600c07028060f80060b80a0181904800605c030d40a02400600c76034060a000600c0703412000c960b8070340604808600c070584500023600c070d40a0a0006
  | 6, 0, 14 => 0xc070343300023600c0d0180003cd0600c0003c230980b633c071480008c26600c0a0480008cce605c160280600011600c073340604800600c460280003c23600c0727c060a00060680a0644f0480060288a0181200011606807028190000f600c070188401083600c0a0182d0004c605c030280900023601c0d0486b000116
  | 6, 0, 15 => 0x19407034d604800600cd50280604800601ca20180003c11600cd40344f34c00600c0703406048d2601c0d0181229011600c071e08900051633c070d40d14800600c07004120002261340d018090004c600cd10280604800600c7611412000236034060483d02c11601c150181200011600c07018120ec26600c0d01829048006
  | 6, 1, 0 => 0x1cae0480008c116180a60344f04800600c07034060483b600c0701812000de600c070181211026601c0d018dd04808600c070580d018b4601c0d0181237011600c060a0000980b606871034db04800600c0a01812000da600c070580100023600c070182d00026600cd90280604800600c0d0180003cd8600c0703406048d76
  | 6, 1, 1 => 0x1c0d1ac0003c11600c0a0185f04800601c06048e409811601c0d2441200011600ce30280604800601c0d0485508c11601ce20480008c116034e1018120201162e80d2e40008c11600c0704c12000e0600c310340622c00600c070340003cc960600d0181200011633c070185200051600c0a0480008c67600c0a37c06048006
  | 6, 1, 2 => 0xce901812000726034782240002c116034d60480002ce8600c07198060480860000301c1304800500c060480039c0b600c070280604838600c070340604844600c07398060000f600c800480008c26600c071041200023600c07208e500023600c072580602400605c03028120002360680d064120004b600c07034060b4006
  | 6, 1, 3 => 0xc0d3bc060000f600c800341200023600cba0340607000600c0a018123b800600c073b40604800601cbc0181200011600c0703406048ec60dc0d0181200011601c0d0181239011601c1202023098116000070b00604800500c073ac0604800601c0d0e46b000ea605c4d0340622c00601c0d0240008c11600c0d0180003c4b6
  | 6, 1, 4 => 0x1cb10480008cf5600cf40280604800600c31028060000f600c160280602400600c073200d22400605c060480007811601c06048003cc11600cf2018120000b600caf0280602400600c070a80604800601c350341202011600007034120002753c4030280609400600c07018120e8266068310281904800600c0703406048f06
  | 6, 1, 5 => 0xc0d028060001f602806048f60001160b803028060cc00600c071b07822400600c070d80003c2361c40a01812000116068070341904844601c060480814411627803028060240060680d064280000b600c07034060ec0f600c07034060483a600c070741200023600c070280622c0060d8060480002c11600c460580a018006
  | 6, 1, 6 => 0xc073200d3ec0061d80d0183900011600c07034061100f600c0703406048fa605c030280003c23601c0d3e4123e011600c0a0185f0000f601c0d2440003c11600ce3028060000f600c070180003c72600c070280003c226104060480002c116034190480002ca8605c030d40a0000f601cf70181202011600c070180007c266
  | 6, 1, 7 => 0xc072880604808601d04018120001160344f0480040c11601c0d0181240811600c070340604901600c070280640000601cff01812000116068070341404800633c070340603000600c7b034060000f600cfe018120006e600cfd01812000c263f0530340614800605c033100a01800605c030280600034633c071b006148006
  | 6, 1, 8 => 0xc074241200023600c0723412000236068071981904800600cd4035082e400600c070a8060000f600c07028062d03461340d0180003c4c600c850340003c23600c461140a0480062c80718c0a04800601c0d0490708c116034fe0480008c1164180d0181200011600c070480008d05605c03028060a000601c160ac06000116
  | 6, 1, 9 => 0xc0a0181243c00600d0e034062e4006068072581904800600c07034121ac08600c071f8060483b600c07034060e80f600d0d0280602400600c07034060f844600cab018120004c601c0d0181243011600c072d40604808600c07238060000f600c07034060490b601c0d0200f08c11600caf028060480061a80742806210006
  | 6, 1, 10 => 0xc06048090001e600c070486b00026601c3606412000a8601c6c0181202011600c073200a31c006194070480019026600c07258060000f601c0d01828020116448071a4060483a6068070d8190a000600c0a01812020be600c0d018002600b64440a0480008c11601c0003c2309811601c0d0191000011600c85034060a0006
  | 6, 1, 11 => 0x1cc40340600011601c0d018000d0116194070341200064605c530340614800601c060a00009811600c0744c1200023600c460040a04800600c071740604800600c0702806048c5601c0a0486b00011600c310d81200023600cc10480008c0b600cae1e0890000b600c46018120001e6000030340607000501c350340003c116
  | 6, 1, 12 => 0xc070340e000ca6028060e4b900011601d170181200011600c0d0480008d16600c070000f08c1e606807048001fc26601c0d0e40008cea60000301c0d03800500c0d018b90ed156000070340603000533cae018520000b600c310340604844600c07034121ac00601c060000f14411600c85114120002360680703514224006
  | 6, 1, 13 => 0xc0d018003000b600c0d018120f40b600c070540604800601c0d0181246c11600c0a0000f08c0b633c070285200023600d1a0280604800600d190280604800600c020280602400605c4d034060b400600c0727c782240060b80a0181200011633c070d40a14800600d0d0280604800601c060480039c11601d180480008c116
  | 6, 1, 14 => 0x5c03018090001e600c070480008d22600c0a0192104800600c0d48012000c2633c0727c0614800600c07288060000f600c07028060483b600c07018280001e600d1f018120000b600c070580a018b460351e0181200011601d1d0181202011601c0d0181247011601c0d0f80008c11600c180181200026606807034120007f6
  | 6, 1, 15 => 0x250070d81904800600c0702806048446494030280604800600c0d018cb0000b600c070b00604800600c0a018280000b601c7e0480008c11600c07028060b400600c180340604800601c2c018120006e601c160340602011600c0703406048dc600c070d80600098600c070480008d24600c072441200026600c0711412001236
  | 6, 2, 0 => 0xc8e018122900b601c822100008c11600c070341200027600c0a228060000f62b8060480802c11600c370181200026600c070346b0000f600c070349104800600c070341215423600c0d3840604808600c070240008c26600c074980600034600c0d02809000236194070340003c64600c070c01200023600c78224000980b6
  | 6, 2, 1 => 0x1c350281202011600c070480808c26600c0a0480008c4c600c59028060240061d80d018520001160c40d0480008c1160680705419048006000030280609400500c07034064a800600c800281200023600c310d8060a000633c06148000980b600c35028120004c600d290280604800600d280340604800600c0703406049276
  | 6, 2, 2 => 0xc070d40d04808601c0d0185603c116028064b812000116068070340003c7f600c073200a22400600c5e0344f0a000600c07054060000f601c0a0480808c1164b40d018122f811600c240480008c2661d80d0181202011600c020280604800600d2c0280604800600c370340604800600c0d0480008d2b601c6c0180003c116
  | 6, 2, 3 => 0xc071980622c00600c072b80003c23605c030040a0480064cc070340600132600c240341200023600c0a018120cc00600c072440003c2663f131034062e400600c0a0193004800600c0a4bc06048006068180341904800600c0d0182800116600c07028060483a600c07034062900f605c4d034060001f633cc303406148006
  | 6, 2, 4 => 0x1c0d4dc8900011601c06048004d811600c073880003c23600c070353504800601c0d048001fc27600c41018120000b600c073200a3ec00600c073dc0604808600c07104060483d605c0302806000c0600c070340604934605c03028060483d600c7102806048006034060485502c11600c070181202051600c18034060000f6
  | 6, 2, 5 => 0x1c0d01800260116034060240002c11600cf20181200116601c0d0193a02011600c07054060f800600c070d80632c00600c070182800124600c76034060e400600c072580622c00600c0a4e40602400600c07028060001f600c07034f9048f8600c370180003c26600c0d0181c001156034064e01202011600c07018e403c266
  | 6, 2, 6 => 0xc07034060493e601c0d0493d000e8600c070582b01800602806048000453c600c072f0060000f600c070340604902600c37034060000f600c07034063900f600c07034060493b605c030080a01800633c072680d01800601c9f0181200011600ce90480008c26600c370340604804600c072b8060a0006018120202602c116
  | 6, 2, 7 => 0xc070180003cf360c40d018280001160687102819048006028060480900011600ce90341200023600c8e01812000d0601c0d0ac0604808601c06048004fc11606836064120000b601c0d35812154e8600c18034060f800600c070341241c23600003028060001f500c0d3f81200023600c070d87822400600c0705926018006
  | 6, 2, 8 => 0xd410340604800601cb10181200140600c850340632c00600c360180003c0b633c070d80614800600c2a0480008c0b62b8060000f02c1160000301c1600400500c070181304800600c07034910007061180a0181200011600c1d018120000b605c030180003c1e601c0d0501904800600c070340803c23605c0302878224006
  | 6, 2, 9 => 0x5140d0181200144601c350280003c116108030281200023602806048b902011600c0d0480008d436508030280604800600c070480008c87605ccf0280614800605ca60280604800606831034120007f600c71028060000f600c310540604800600c8e0480008c0b600c0710c120002363c403028120002360680724c58048006
  | 6, 2, 10 => 0xc070340604948601c0d35812020e8651c070340604800600c071b00604808601c0d018003001160284f0480008c11601c0d018120f411600c850347822400600c760340600132601c0d0480051811601c0a0000f08c11601c0d0181200027600c070340603000600c07034060a008601c01034120001161d80d0180003c116
  | 6, 2, 11 => 0x34200181200011600c075280604800600c0d13c0003d03633c850340614800600c9d0480008c0b600c06048004140b600c07028121ac006068070641200051601c0d1e08902011600cab0280604800601cc40280600011630c0d0181200011601c0a018000d0116194070281200064600c070181200149600c0703412010236
  | 6, 2, 12 => 0xc0a018392e400601c0d0181253011600c1d0180003c0b600ca701812000d8600c5b0341200023600c372080621000600ca70480008c0b601c0652c1202011601c782240009811600c072ac0604800605c0a0180900011601c0d018cb000116034060200f02c11601cd604800098e8601c0d2a80008c11601c0a01828000116
  | 6, 2, 13 => 0x1c0d018330001161d00d0181202067600c16028060004c60180003c2602c11601c0d048c508c116280070354f14800601c0d35812000e8600d4e0340604800606807028120007f600c0701812000e7601c3601812020116028060480033811601c0d1480008cb36028060480804467600c074601200023600c0a018120014d6
  | 6, 2, 14 => 0xc0a01812290c2600c070d445048006068070642800026601c0d0181254411600c18028060480061340d0182d0004c605c4d03409000236068071a4c604800601c1602806020116540070340604800600c074740604808600c07034001c023600d110280003c23600c070343e00023601c540340604800605c0a01812020116
  | 6, 2, 15 => 0xc070181255c26600d11028060a000600c310480008c26600c07198060b400600c070195600026600c070182800087600c7d03412000236068075555404800600c070289104800601c1904800098a8600c073c80604800600c070340604953600c071e0890001e600c070580d01808600c0710c060a000605c0301812001526
  | 6, 3, 0 => 0x1c0d06412000a8600c0d018120015c6460060480002c11605c0a0181200011600d5b03406048006068071b01904800601c0d56812020116448071a40003c23600c070280900023633c07018520001e600c0a1e0890000b600cae018120200b600c0756412000236034060e40002cea62140d0181202011600c0756006048006
  | 6, 3, 1 => 0xc760340604808601c0d3580003ce86448fe0181200011600c070d40a0480860b803028060000f633c0a018520000b601cb1018aa00011601c580480038011600c0757c060000f600c070340604957600c071641304800600c461b01200023600c07034060015e600c370280604800601c0d0195d04808601c4101812000116
  | 6, 3, 2 => 0xc07034120e023600c070340603800600c0d2e40008d15600c5b034060a000600c070d40104800600c5302812000236000030280900023500c07034061580f6448071a4060a00062000d0181200011600c070281202023601c0d0484408c11600d2d03406048be600c461f806048006000030d40a0240054602001812000116
  | 6, 3, 3 => 0x33c5e0344f14800601c360180003c1161180d0480058411600c06048000784c6028060000f04467600c0d018121540b601c1d0181200011600c071f80003c23600c070180026026601c0d0180c000b3600c07028910000f600c3110c1200023600c0d048a408c0b600c0703406048b4601c0d5800604808600c0713812000236
  | 6, 3, 4 => 0x5c0a0180003c1161d00d0180003c67600c07034060243d600c460341200022633c072680a01800600c07198060001f601c060480807811600d650341200023601c0d0180059011600c1858c0604800600c0d0193804808600c370188400083600c0a0181200162600c070353722400601c690180003c6e600c9202806048006
  | 6, 3, 5 => 0xc0759c0d01800600c360181200116600c460580d00023600c071f8060a000600c310340003c23600c7d034060a000600c0720806048e4600c06048080980b6068070580d064006068030285f04800601c660480008c11600c07034064e808601c0d0640003ca8600c075980604800600c070480008cb6600c0a018120f44c6
  | 6, 3, 6 => 0x2140d0180003c11601c9d0480008c11600c0a0480008cc26068ae064120000b600c07018125a426600c073041200023600c072b87822400600cc303406148006254070341200023600c0a0181200168601c2b0280604808605c1003406048006028060480802c1163f0030280602400600c070348b00023600c3101828000266
  | 6, 3, 7 => 0xc07164580a000601c010281200011600c075ac0604800600c0701800300266068760341904800601c0d0643e000a8600c07018120f426600c070340604969600c070d40d40000605d310280604800600c07034910016a633c072b80614800600c460280604800600c0a0181202400605c4d0340003c2361080703406048086
  | 6, 3, 8 => 0xc61034060016e600c0703406000c0601c0d04800190e8600c07034060483d600c070341200146600d6d0280604800600c075b00604800600c07054060484460680727c1904800605c4d034060a000600c0a018122e408600c072100008c8361780d13c1202011600c7603406048046068070341900098600c0d244ef048006
  | 6, 3, 9 => 0xc0a0181200174600c0d0a4120010360c43601812000116304060480002c116448030280602400600c0727c060000f65cc0d0181202011600c07034065c800601d71018125c011600c070347822408600c0747c0604800600c07018cb00026601d6f0181200011600c3110c060a000600c070343e22400600c0d0480008cd06
  | 6, 3, 10 => 0xc071040602400601c0d018125dc1161a8075d80614800600c0d0180803c0b60c40d06412000a8633c070340614808600c07034aa00023600c0d0480008cd86000070341404800500c0d0181200175600c180340604844601d130181200011601ca20480008c11600c070584501800606831034190a000600c070d806024006
  | 6, 3, 11 => 0x1c0d0197b5e811600c070d80604808600cd40348a22400600c0703406001796034060480045811601c060000f07811601c0a1e08900011600c0a0181202067601cae0181202011600c07034060494c600c46028060000f601c0a35812000e8606819048000980b601c0d018125e011601c200181200011600c070194b048086
  | 6, 3, 12 => 0xc070040d0000f6000200181200011500c761140604800600c075f4585f0006180030285f048006028060000f02c11600cba074062e400600c0d244ef0000f605c0302806048086068030280602400600c070341231423600c071b00622c00600c060480021c0b601d18018390001162e80d018b902011600c0723806048a46
  | 6, 3, 13 => 0xc070580101800601c060480049011600cc3034060000f600c07034060497f600c2416012000e0601c060485509811600c07034060497e601c0d0180902011600c0a13c0003c23600c07034060f40f600c07034005180f600c070340604951600c0d0480008c4b600c0d018120100b600c070343200023600c070580a018086
  | 6, 3, 14 => 0xc310281200023601c060240009811600c0d0bc002fc0b60340a0180900011600cd5028120002360680a064122e400601c0a06412000a8600c850340604808600c353640a04800600c070340604981600c07034783ec00601c8201980000116068070341932c00601c150480008c11606807028190a000600c4102806048006
  | 6, 3, 15 => 0x1cb101812020f561780d13c0003c116034061480002cb3600c800181200026600c07284060000f600c071980900023600c07034120ec23600c071040604800600d18018120000b600d110287822400600c310340600098600c070181200183600c070355a04808601d820181200011600c0a0184f0a000601ce201812000116
  | 6, 4, 0 => 0xc5b0340632c00600c070342d00023633d110280614800600c0a17c1200023602806048000444c601c0d0181261811600c070480008c726448071a40632c00600c070342500023600c072c4062a8006068070358504800603406048c502c11600c350285f04800600c461640a0480060600d0480008c11601c0d61012000116
  | 6, 4, 1 => 0x900d01812000116448071a47822400601c0d0183900140600c07034060498a600c7b0341200023600c0a1e00602400600c0702806048b460680d0640003c0b600d890280604800600c070340600188600c070341211023601c0d0181261c11600c0d224003280b600c0d018001c00b600c0d0a00008c0b600c0d0183e0000b6
  | 6, 4, 2 => 0xc072381200023601c0d0185503c11600c0d018280004b6068070580a06400600c2a13c1200103600c070280600098600c070a81200023600caf2080a01800600c4602812000226034fe0181202011600c0a0180003c67601cae0180003c11605c1a028190480061340d0480008c4c600c070740604800600c070287831c006
  | 6, 4, 3 => 0x68850341904800600c0a018120200b63a4060480009811600c071600003ce0600c75018120000b6034060b40002c116180030280602400600cae0181200116600c0a62c1200023600003018090001e500c07104060000f600c07034120e823605c03028060000f600c0759c0a01800600c460580a00023600c07018120201e6
  | 6, 4, 4 => 0x400d018120004c600d8c0280604800600c070d40a40000600c0d018120e00b600c072741200023600c070181200105600cc3034061a000600c310340632c00605c4d03406000c0605c4d034060483d600c31028060a000600c7d0347822400600c072581200023605ca2018120001164440a0181202011601c060200f098116
  | 6, 4, 5 => 0x1c120002314411600c310347822400600d8f0280604800601cb10180003cf5600c07034060498e600c180540604800600c0729c1200023600c071645832c006068070d8190000f633c7d0340614800600c07034060018d63a40d0181200011600c070d80600070600c070d82800023600c070d8060f800600c070340007c236
  | 6, 4, 6 => 0x1c060480021c11601c0d01839020ea600c070340604992600caf0281200023600c350280602400600c5e0344f04808600c0702806000c06068070359164000600c460340003d616238060480002c11600c07028060483d601c43018120001163c40a0181200011600caf0d40a04800600c07074060000f600c07034060a0446
  | 6, 4, 7 => 0x1c060e400098ea601c0d0181201011600d730340604808600c075c40604970600c0a0490f000236654070181200194605c4d0347822400600c0d0188b0000b600c071980003c23601c0d0181264c11601d180181202011633c310340614800600c0a018090002361080a0181200011600c070341404800600c0731006000346
  | 6, 4, 8 => 0xc8511406048006034fe0180003c11633c071380614800633c070340614838601c450480017011606807064120001e600c0703406049976448070b006048006514030280604800600c072881200023600c070340604996600c060480009916633c530280614800633c071645814800600c0d018122640b600c070280632c006
  | 6, 4, 9 => 0x1c0d06412110a8600c0d0181200116601c7e0181202011600c072b80604808616c0d0181200011629c060480002c11600c07034060499a601c0d0bc002fc11600c070340604978600c200181200011600c070340604977600c460480008c1e600c070359904800600d980340604800600c07198060a000601c0d0190703c116
  | 6, 4, 10 => 0xc0703406049a0600c0a2281200023600c0767c0621000600c070040a0000f6000030080a01800500c07258060a000600c07460060e400600cba034062e408600c0a018090004c600c075f59e21000605c030281200022601c820199d00011601d180181200011600c07034065ed7a600c07670120019b60680a064120000b6
  | 6, 4, 11 => 0xc40d0181202011601c0d12812000116068310d81904800600da30340604800601c0d2240032811601c0d018001c011601c0d0a00008c1164440a0180003c11601c0d0183e00011605c030580a00023600c070340668800601c820188402011600c160280617c00600c072080104800600c0703406049a1605c4d10406048006
  | 6, 4, 12 => 0x1c0d0485608c11600c310d8060000f600cc10180003c0b600c0703406049a4601c0a0181215411600c070541200023601c69018120e86e600c0a0181902400606807034120002760680744c1904800600c070181215426601c0d05012000a8600003028060cc00500c070340602408600c07028783ec00601c6c0480008c116
  | 6, 4, 13 => 0x1a8071a40614800600c0a019a604800601c0a0180900011605c030280622c00600c1d018b900115600c076080604800600c07058c40180060680d0641200116600c070c00604800600da5018120002660c4060480009811600c0744c060000f600c070d80622c00601c591601202011600c07034122902361f40d01812000116
  | 6, 4, 14 => 0xc6f0340600034600c240181200026600c070340604987600c0769c0604800600ccd018120000b60680718c0d04800600c0a018120004c600c07048e408c26600da50340604800600c0d018123140b600c800280604800600c0a1e04f22400600c0d0180003d166034121ac0002c11600c180341200023600c0703584048006
  | 6, 4, 15 => 0x1c4e0181200011600c072f01200023601c0d018120e011600c370341200023600c0703412390236068072b819048006034062e40045411600c076a00604800601c0d018121e811614c0a0181200011601c0d048000881160000a01809000115280070351422400601c0d0181404800633c0a0184f1480060680706412001246
  | 6, 5, 0 => 0xc070480008cf3600c0617c120001e600c0a4c01200023601c7e0180003c11600c0d3f8060480863c4030280602400633c0d1480008c0b600c0701812001aa60c4430181200011600c240340604800603406048a402c11600c071e40d1e000601c160340008c11600c070180003d246068ba034192e400601da901812000116
  | 6, 5, 1 => 0x6807034280007f600c07054060a000600c710281200023600c07034060b43d601c06048002d811600dab0340604800600caf0580a018006068070341902400600c710d40a04800600c360480008c0b62b8120002302c116108030280602400600c07034061540f600c07388060000f600c0d018120ec0b605c030480008c1e6
  | 6, 5, 2 => 0x280613c1202011601c0a0180803c11601cc10181200011600c076b8060000f6068070341904808600c0701812001ad61d80d0480008c11600d110280604808600c070180803c26601c0d0188b00011600c0d01812001ac601c0d048001fca8600c0a0180003c4c600c0d018121100b60c40d0180003c11600c0d0182d0000b6
  | 6, 5, 3 => 0xc0d01812001b1600c070280604992626c072680d01800600c07410120002360684d0345f04800600c076c00604800601c0d0183803c1161340d018120f44c600c0d018123c00b600c073fc1200023600c0701812001af600c0a01812094006068070354f14800601c591600003c11600c18034060a00060280604800308116
  | 6, 5, 4 => 0xc07198060483d6448071a40604808600c0a01812001b6600c070181201026600c0a01812001b5601c0d018aa02011600db4034060480063f04d03406024006034120202302c11600c0a01812001b3600c0703406049b26278070340604808600d060341200023600c24034060000f600c2a018120000b60000303429048005
  | 6, 5, 5 => 0xc0a6e80604800600c460d40d04800600c070340604993600c074600604808601c1506412000a8600db90280604800600c076e01200023601c162c40600011601c062100020c1161180a0480008c11600c6f0580d01800600c0d0183b03c0b600c0d018120e80b600c070181200087600c0719806000c0600c06048006dc0b6
  | 6, 5, 6 => 0x208fe0181200011600c9d018120000b600c076f80604800600c070bc002fc266448030280609400600ce90180003c266508030281200023601c82019bd00011600c070340604804600cba0280602400603406048003401160000301c060140050480008c2602c11600c0a01812001bc600c7b0347822400600c0703406049bb6
  | 6, 5, 7 => 0x5c030280609400601c0d018aa00011600c070340641c0f6034060480036011600c075f5c022400600c0d3f8060000f600c070d80604844600c0a0181200116600c072080601400600c36018280000b601c0614800098b360600d06412000a8600c0d0180007c0b600c072e00d01800600c0703406049bf601c0a01839000ea6
  | 6, 5, 8 => 0xc310340602400600c07018001c026600c070a00008c26600c071f80604808600c070183e00026600c07104060b40060680710c1904800600c0701812001c2605c03028060b40061d8b10181200011600ce9034060000f603406048002ec11600c5e0344f22c006704070340600132601c06048c509811600caf018120001e6
  | 6, 5, 9 => 0xc0d0181242c0b600c0710c060000f63c403028060000f600c070000f08c51600010034060480050691102819048006068070640003c26601c0d04800324116068070641200087600c072080667400600c073100d00023600c070340008c34600c071987822400633c030280602400600c0d01812001c3600c0722400328266
  | 6, 5, 10 => 0xcba0350f00023600c070340600070600c07034060f800633c071980614800600c070180003c876028122e40008c11600c072080621008600c070d40d0a000600c070180403c26600c070347803800600c8e0180003c0b6
  | 7, 0, 0 => 0xc59034060000f02dccf01c590340614800700cb1034060480002dc03034122240008c0b700c07018120002620dc0301c0d01839000b37068070341222400045c0301c820188400011700c07034360480008dc0000c071b01200023601c0d01812000112cdc0006807034190000f6000171340d0180900180301c4501812000e0700c073440d01812001d1200c070480008c267
  | 7, 0, 1 => 0xc077180604800099c0301c82018580000f700c072080604800651c1700c070480008c26700c070340604800369c1700c0d0281200023700c070181200026455c0301c0617c1200026700c0d0280617c12001c030c40d0181200011700cba03406420b9001c07034120002319011700c07035c501889001dc400c070340604800700cd501c0d01812001c9401c0d01812000117
  | 7, 0, 2 => 0xc07034060480020dc0301c0a0181202011700d3101c0d0180003dc031780d01812000c2700c07035c701812001c0301c0d048d300023700c07034120002319dc0301c0d37c06048007068030d8060480002dc0301c66018120004c700c071b00604852001c0724c0d0181200011700c070480003c23099c0301c790340604800700c070040a01812001c0301d7d03406048007
  | 7, 0, 3 => 0x680301c1200023099c0301c0d0181200115705c031640a01812001c0301c0d0185f04800700c070280667812001c0338c070340604800700dca01c0d01812001c0301c35034120000f700c072084501812001c00448071a4060000f600c070340604800501c0000c070280602400600c077240616012001c0301c591601200011700c07035c801812001c034c40d0184f048007
  | 7, 0, 4 => 0xc071980606412001c0301c0d0181200034700c071645804800381c032e807028060000f700c07018120a000099c03178070180003c26701c0d01812154113a1c03734070340604800700c7401c0d01812021c0301c0d019cc04800700dcb01c0d01812001c0d018120000b33811701c0d018120217a045c171340d0181200011701c0d0182f04800045c03034060e4120000b7
  | 7, 0, 5 => 0xc07034d60480008dc0317846034120002371a80301c6901812001c1a00c070341200023700c0773c0d01812001c0000c070280604808600c0701812000261b9c1a00c07034c604800700c07018120000f145c031140d0480008c0b700c073040604800511c1a17807034190480070680301c3503412001c03738070341200023701c0d0181260000045c0301c2a03406048007
  | 7, 0, 6 => 0x1c0d0180003c112cdcf100c070340609400700c072080a01852001c03034060497c0000b700003034062e40045580301c0d01812001d370680301c0d04800191c1a01c310341904800700cd4034060480002dc031d0070181200026700c075f40616012001c0374807034060480070000301c0d04800089800000030280602400500c077440d01812001dd000c0703406048007
  | 7, 0, 7 => 0x4480d018120000b045c0301c0d018120006e701c0d0480008c26045c071640d018120201170000303406048a402d80301c0a1e0062240070000301c160340008d80301c061601200083700c070180003c2620dc0301cbc1e0060480071d0070280604800045c032e80d0480008c0b700c0d018122900b309c1a00c07018120005170000301c0d018120e180301c821a412000237
  | 7, 0, 8 => 0x1dd50340604800045c0301c0d7501200023701c0d01812020113a1c0301c0d0181201083700c070280604800381d1200c070340003c23700c7401c0d01812001c0301dc60185804800700c075f40d0180003dc0000c071f8060000f633c030280613c12001c07034190480008c11700c070190804800099ccf00c07028060000f700c070c40d0180003dc6501c0d0480008c647
  | 7, 0, 9 => 0x34060480003c0b045c0301c0604800099d9700c07035d80480008dc07164060480009811700c070340675c12001c17034060480002c11700c070343601828001c0301c0d0180003c83700c070340675812001c0301c160340614800701c0d018123d800045c0006831034190480060b80301c0d01833001c034c4071f806048007000032b8120002302d87101c0d01812000117
  | 7, 0, 10 => 0xc070280604800329c0000c31034060000f600c070351401889001ccf00c0d0480008c0b700c0d018120013202dc0001c66018120001164480301cb101812001c030340613c1200115705c0301c0d0000f08dc0301c0d0190804800701c0d0197b04808045c0301c0d0180003d15700c070340617c0003dc0000c0701812000b6601c0d018120016e045c0338c07034060000f7
  | 7, 0, 11 => 0xc5e01c6c0480008dc032bc0d0280604800700c07018120007f099c1a01c0d064120a000700c07035db0480008dc0d358060480002c11700c07034691e089001c1a034060480002c117000031d80d0480008d81a00c07064120002674480301c0d01828001c0301c780480008c26700cd401c0d1e089001c032b806048520000b701c0604800098113a1c0376807034060000f7
  | 7, 0, 12 => 0x301c591600003d803118070281200023700c070d40d1e012001c0301c0d7781200023700003028060480030980301c0d7740604800700c070340604800771c1a00c070340003c2371a8031d80d01812001c0301c6c0181234c0070000301cc1018120018a000c070181200026700c0703406048083a9c032bc070181200026700c070340604800765c03034120002302d447
  | 7, 0, 13 => 0xc07035e101812001c07034060489700011700c5e0340613c0003dc03208760341200023733c070346901852001c0005c4d034060000f600c4601c4503412001c070580a0181200011700c07034780480008dc0316485034060000f700c077800d01812001c0301c0d77c1200023700c070d40a04852001c1700c07034060a000701c06048000999b045c1a00c0701828000267
  | 7, 0, 14 => 0xc071e00604800145c0301c0d0180003c6e701c0d1601200023045c9e01c0a0181200011700c0701812000263a9ca000c070340604800700c461340d01812001c0301c6c018120000f700c0703406048001fdc03788070340604800701cb10340604808045c030280613c1200011700c07028121480008dc0301c0604800098a871940301c0a01812001c0301c0a0180003c117
  | 7, 0, 15 => 0x680301c6c01812001c0000c460281200023600c07034121a00008dc0379807034060480070680301c0d53c12001c070340604808044f5700c740340613c12001de500c070340604800701c0a01812000113a9c031d007034060000f70001a01c0a0641200180301c0d01812001e4701c0d018120019b045c0301c660181222400778c0301c0d0480008dc032e807034060483b7
  | 7, 1, 0 => 0x30480008c2602d80301c7e0181200115700c07034064200003dc0301c0d7001200023701c0d0180003d6e045c0301c0d01812020be700c075f48201884001d1101c0d0480008c11701c590185804800045c0301c0d018aa00011700c7101d1301812001d1201c69018120006e700c0d0480008c0b045c072c4060480009811700c0703406048002a1c0000c0701884000836
  | 7, 1, 1 => 0x1cb10340604800045c07034122240008c1171800301c0d0480008dc0301c0d01852000b3700c07208062100020dc034c407028060480072e8072080d01800045c0301c0d0480008d03700c07035e901812001c037a0070340604800700c0703406001325b9c0000c0d01812000d0600c0d0180003d3202dc0301c4d0340003c23779c0301c0a01812001c07034060e412020117
  | 7, 1, 2 => 0xc077ac0d01812001ca006807034190480072c40d3f80604800045c0d1e0060480002c11700003034060480036181a01c0d064120007f701c060e41200026045c032140d018125f000700c06048520002602ddea00c07034060000f700c070d46303412001c0001ca20181200011600c072080a0180003dc0301c0d0181231411700c0d0480008c0b309c071640d0180003c117
  | 7, 1, 3 => 0x7b40301c0d01812001c0301dc9028060480071a80330c0d01812001c0703469018120201170680301c0d0640003dc1700c4d0340602400700c077b00d01812001c0301c0d1e00003c23700c46034060480002dc03178071640d0000f71a803034060480002dc07034060000f044e87068070d80604800045c0301c4d034060a000700c0d018120240002dc0301d7d16458048007
  | 7, 1, 4 => 0xc07034060bc52001c9b00c070580a0180070680301c1222400099c07034060e41200011701c0d018392e400045c032080d01812000d8700c46034060480040dc032080d0480008c0b700c0701812000262cdc032bc0d0184f0480070680703419048002a1ca000c07034060000f700c07035df06412001c0301c0d0180003c7f700c070359101889001c0301c1503406048007
  | 7, 1, 5 => 0xc07034060000f2a1c03468070340604800700d1901c0d01812001c9e00c07034060000f700c073200d01812001c0000c0a048b90002360b8070340604800045c0301c120002319026705c4d0340617c12001c031780701812000b672500301c0604800099c0301c0d0180003de47068030c40d0480008dc0001c0d0486b00011600c070580d0180003dc0301dee03406048007
  | 7, 1, 6 => 0x4480301c690180003dc03178070340622c00700c0703406048002cdc032b8060480003c0b700c07034c60480008dc0301c0d1e14f0480070680301c1603406001c071140d0480008c11701cb10185804800045c0301c930181200026700c070d40d0480008dc0301c0d0000f08c0b719403034120002302dc0301c0a0480008cbf700c310340604828001c0301c0d0180003c5c7
  | 7, 1, 7 => 0x1c0d0181267400045c07034060497c00011700c070340648412001cd401c0d018120001172500301c0d01812001df200c070340604800700c07035760180003dd1200c070281200023700c077c40d01812001c0703406048007c011700c071f80642012001c0301c7902806048007000030280613c0003d9ef00c070341200023700c071b07801812001c0301d7d02806048007
  | 7, 1, 8 => 0xc07034060a00002dc1700c070281200023700c070280604800455c0301c0a0185f04800700c070d40a0480003dc0301c930340604800701cb1034060000f045c0301c0d01812001f3733c0301c6601812001c1a00cae018120000b700c070181200023145cba01c0d0480008c11700c070182f04800099c1a01c060641200026700c07028060480020dcfc00c0d018120000b7
  | 7, 1, 9 => 0x301c660180900180000c07034060483b61a8cf01c0d01852001c0301c0a018120003477d40301c0d01812001c0703406049f400011701c0d0180003c113d5c0301c9a0340604800700c070340604800301c1700c0d018090000b700c07028120000f08dc6a01d0a0340604800701c0d0181221008045c0000c0d0000f08c0b6000cf01c0d1480008d80301dc602806048007
  | 7, 1, 10 => 0x1700c35028120018a000c7d0340604800700c074a40d01812001c1a00c070281200023700c0703406048553a1c0301c6c018120010371800301c0d01828001c0000c070d81200023600df601c0d01812001c1a00c760340604800700c07034060f8002a1c0301c0d018120217a700c070348a0180003dc07034d6018190480070680301c3502812001c0301c0d0182f048007
  | 7, 1, 11 => 0x1700c0a0480008d8031c40a018190480070000301c0d0182d00180000c0a0185f04800600c071640d01809001c0301c350341231c00733c070341200023045c0703406048004c81170000301c06048001c986000c071b0060480077dc070340604800045c07034060e40003c1170000301c0a0480008981a00c070340600098701c0d018dd04800045c032000703412000237
  | 7, 1, 12 => 0xc071140604800171c0301c190480008c2672501a01c0d06412001c0301c0d01812001fa705c030280604809001c0301d2c0340604800700c07034060000f7e5c0301c0d048001fce8700c07035c50480008dc0000c07034060484460680301c9f01812001c0301c0a018120a000700c5e01c0a0180003dc0301c0d019f804800700c070341200023131c0000c0d018280000b6
  | 7, 1, 13 => 0xc070341200023141c031c4070181200026700c710340a01812001c07034064b81200011700c0d01812000bf02dc0301c0d0180003cb377f80301c0d0480008dc0301c0d01812001fd700c07035fc01812001c0301c93018580480077ec0301c0d01812001c0301c0a018120006e7034060480008c0b045c1a00c31034190480070000301c160280008d80301c3601812148007
  | 7, 1, 14 => 0xc070340003c23191dff01c0d01812000117000032000d0480008d80301c1603478018007068070341904990001c9400c07034060000f700c07034064c012001c0301c590340604808700c070352f01812001c0301c350341904800700c071980604800045c0301c0d0182f000bf705c030280604852001ca000c310340604800701c0d0180003df0045c031d00702806048007
  | 7, 1, 15 => 0xc07034128000008dc0000c070a80604800600c07034120016a08dc0301c93034060000f701c0d0281200023045c001340d018120004c6000032140d0480008d80303406048d30000b700c07034190480008dc07034690180003c11700c241640d01812001c0301c1602806148007068030c40d01828001cfc33c070340614800700c5e034120002302dc03018120000f0980b7
  | 7, 2, 0 => 0xc078080d0480008dc1a00c06048000980b700c070181904800145c032b878018120000b700007034120202304581700c0703406000c072511201c6901812001c033505e0344f04800700c072380604800309c0301c0d0181200201705c0301c0d018120f5c031c4070340604800700c077540d01812001c0301c0a0190804800700c0703406048083a1c030c40d01812000a87
  | 7, 2, 1 => 0xc071b0060480008dc1700c4d034060000f700c07034060bc0003dc1a01c0d018190000f700c850340604852001c0000c07034060483a600c07034065ec12021c0301d55034120002374480301c0d018cb001c0301c0d53c1200023700c070340622400329c0301c0d0181200203700c07034060a00008dc9400c5b0340604800700c07034060000f301c0000c0723806048006
  | 7, 2, 2 => 0x680301c0d67812001c1a00c070281904800700c07028780480008dc0301c0d8101200023701c0a01812000113a1c03034d6018120000b700c760347801812001c07034060000f4c8117000070480008c2604580301c3502878048007034060480002c11131c07034060485202011700c0701812000263a1c1a01c0d450060480073f01700c0a01812001c071640a01812000117
  | 7, 2, 3 => 0x448074280d01812001c0301c0d0181225c00700c070340604800821c0000c070d8060a000601c060485200026045c0301c9f1e00604800701c0d0181281c00045ca000c0702806048007000070d40d048000458032bc070280604800700c070360601812001c0301c0a018120007f701c0d01812000114f1d1200c070347822400700c070340604800815c033500703508048007
  | 7, 2, 4 => 0xc0702806048002a1c4601c0d018120001171a8070340604800045d1200c0d0180003c0b7448cf01c0d01852001c0301c0d018120020a700d0e01c0d01812001c1700c070347822400700c070340003c23099c1a1c4070341904800701c0d0181202400045c0d018190480002c1170680301c0d018cb001c0301cb10340604808700c070340682412001c1a00c07028060a0007
  | 7, 2, 5 => 0x8380301c0d01812001c072080d0480008c11700c078340d01812001cf100c070341200023700c0703406048083d5c07034060480058411700c070340003d6a08dc0301c0d8301200023700e0b01c0d01812001c0301c0a01812000ea700c07035140480008dc0001c060480014411600cd42e80d018b9001c0301c0d0640003c23700c071a40631812001c1a00c0a018122e4007
  | 7, 2, 6 => 0xc07164060000f099c0301d550195404800705c03034060000f02dc1733c07034061480077040301c0d0180003dc0301cb10181200026700c070488900023099c17298070340604800700c710340613c12001c0000c070480008c1e6000032bc0a0181200187401ca20181200011700c070360f01812001c031c407034060000f700c0d480060480002dc0301ca201812000117
  | 7, 2, 7 => 0x5d1200c0a01812001c0000c07198060000f600c07036110480008dc0301c0d01839048087068071640d06412001c0301c0d0182800026701cb10280604800045c9400c31034060480071080301c0d0480008dcb200c070d40d04800701c0d018122e408045d4200c070340604800700c070340604800089c0303406840120000b70680301c0d1e089001c1a00c3103412224007
  | 7, 2, 8 => 0xc070d8060480003dc1a29807034060480071940301c0d048002fdc0301c06048520001e700c070580d0180008dc0000c0a0480008c0b62500724c0d01812001c070344f0480008c11700c070340684c12001c0301c350341222400700c070340606428001c1a01d0a0340604800700c070d46302812001c6501c0d0480008c11700c070340604800849c031e006048000980b7
  | 7, 2, 9 => 0xc0d77c060480002dc1700c07104060480073f0070340604800045e1500c070340604800700c070480008c26651c0301c0d018120e0b3700c07034060483b455c0301c0d018120021472500301c5916012001c0301dec0280604800700c07034121ac00045d2d01c0d0181202011706803034060000f02dc0301cb103406048007068cf01c0d01852001c0301c6c01819048007
  | 7, 2, 10 => 0xc070340604800861c0301c0d0480008e17701c0d018124f400045c0301c0d0180003ce8700c071649316012001c035f47b0340604800700c0a018121480002dc0301c0d1e0060bc007068310340606412001c07034060480004616700c070180003c2666dc032b8060480008c0b700c070181222400145c032c40d3f80604800705c03028060480003dc0301c060e412000267
  | 7, 2, 11 => 0x1c0d018126f400045c00194070341200064600c071340d1e089001c1a01c0d0655404800705c1a00c0a01812001c0301cc80280604800700c071141200023099c03178070a80604800705c070340602400045c032e80701812000f37000070340003c2304580301c0d1a40604808700c0701a1904800099c0301c16028060000f700c070347867812001c07028060e412000117
  | 7, 2, 12 => 0x680301c1602806001c0301c0d0180003d9b701c0d01812000ce045c0000c07034121ac00600c070d40a0480008dc0303406048680000b701c0d018120201119dc0301c0d018120014d700c07034060e412001c0301c0d018392e400700c07034060000f86dc0301c0d018120021a7448070340604808045c0301c0d1600003c2372780301c0a0180003dc0301c0d0480008d947
  | 7, 2, 13 => 0x33c071340d01852001ccf00c07034520002372500301c0a01812001c0005c030580a01800600cba01c1200023099c03298070341200023700c85034060480003dc0301e0d034060000f700c070340686412001c1a00c070281222400701c0d0181904800191c0301c060497c00026700c0702806048002cdc0301d0a0341200023700c76034060480008dc033500701812000267
  | 7, 2, 14 => 0xc070340616028001c0301c9302806048007000071b00604800045a1e01c0d0181200011700c078740d01812001c0301c0d018120021c7448070181200026045c07034060480803c11700d1101c0d0000f08dc03034060480002d03700c07164061600003dc0001c0d0182800011600c070281200023191c1701c0d0181202011700c071140d0480008dc0301cb101858048007
  | 7, 2, 15 => 0xc070361106412001c0301c0d01812290c270001a01c0d048001fd80000c070540604800601c0d01812000bf045c0301c0d0181267400701c0d0193704800045c0301e1f0340604800701c822c40604800045c0d018122240002c117068032140d01812001c03060070340604800700cd401c0d01812001c031780d13c1214800718003034060480002dc070343601812000117
  | 7, 3, 0 => 0xc07028060bc12001c1a01c0a0181904800700dff01c0d01852001c0301c0d644120002370000301c0d0181229181701c060480009811700e2001c0d0480008dc07034d60181202011705c0d0280604800045d4500c0d018120000b700c071644501812001c0301d551a406048007068070340604808045c0001c0d0181215811600c072c40d0180003dc0301c9a02806048007
  | 7, 3, 1 => 0xc07018120019466dc031180a0181200023700c0d1e0060000f02dccf00c070480008c26700c070181200132099c0344407034060a000705c0301c660480008dc0703406048d300011700c070340604884021c0301c0d0181200221700e2001d0401812001c0301c660185f048007178070341200023045c0301c1603406064007448070340604800045c07018120000f098117
  | 7, 3, 2 => 0x32e80d2e40008d80301c0d1e1c022400700c3701c0d01812001c0301c361e00604800733c0301c3503412001c0301812000230980b705c070340604800045c032b806064120000b701cd60181200026045c1a01c0604800098117000030600d0181200180000c072b81200023600c070d40a048c7001c0301c0d1e0890000b70680301c360180003dc0301c0d0180003cf57
  | 7, 3, 3 => 0xc078900d01812001c2e00c07034060000f733c07034061480002dc032e8460340604800705c030287801812001c031340d018120004c700c070040d0480008ddce01c0d0181200011701c0d018120001188dc0301c6c018122240070000301c06048e409980000c070349104800600c07034060e40003dc0000c073881200023600c070340637412001c0301c0d88812000237
  | 7, 3, 4 => 0x68070346906412001c071340d0181202011700c071140d0000f08dc031d80d0181904800700c070580a1e006001c0301c0d0480808c11701c0d3580604800045c0301c0d8941200023733c0301c0604800145c1a01c0d0181200011700c070d40a06412001c0303406318120000b726c0301c0d01812001c03350070340634c00700c4601ce201812001c0301cae01812148007
  | 7, 3, 5 => 0x30dc0d018120018072086901812000117180a601c0d01812001c0000c0703406048e4600c070359e0480008dc0303406048001900b700cba01c0d0180020dc0301c53034120002370000301c0d0240008d80301c060480003c1e700c07028190480008dc0301c0d0181200226700c07034060483a1b9c0000c0d1e0890000b63f13101c0d01812001c0301c0d0480008d447
  | 7, 3, 6 => 0x1c0d018121ac00045c03028060480003c0b700c850347801812001c0301c0a018120020370680301c0604800079c0301c120002309811700cba0344f0480008dc0033c0d018520000b600cba01c0d0000f08dc0301e2803406048007000070580d018000458031c4070280604800700cd40340613c12001c0301c0d0181200227700cd401c0d0180003dcba034060480002c117
  | 7, 3, 7 => 0xc9201c0d01812001c0301c0d8a812000237000ae018120000b045807034780181202011700ca601c6c01812001c0301c060000f4c82670001700c06048000798030dc820340604800700c0a018122e40008dc0000c070341202023601c0d0180003c1119dc0000c0701812000f361a80301c0d01852001d1201c0d0180003c11700c07034068a412001c6000c070d806048007
  | 7, 3, 8 => 0x680301c0d17c12001c031780d13c1234c00700c078ac0d0480008dccf034060480002c11700c07034060483d131c7401c0d0480008c11705c07034060000f045c0000c710280604800606803028060480002dc0301c820345200023700c0703406048442a1c0301c1200023098e0700c070340604800589c6005c030280604800700c070d40d04800045cfc00cba034062e4007
  | 7, 3, 9 => 0x68070341904884001c0301c06048090002670007603406048000458030340a0181202400700c0702806048003a1c0301c060480014411700c06064120002602dc0000c07034910000f601c780181200026045ccf00c070340003c237000070d40a048000458037dc07034060000f700c0d0bc120002302dc03034060480002c4c700c070340604852021c0301c0d1e089000237
  | 7, 3, 10 => 0x6807034060000f045c031780d13c120000f700c078b00d0480008dc1a00c310d80604800700c070280682412001c0301c1603406224007034060480002d44045c5e01c6c0181200011700c4601c0604800099c6a00c07018120002670000702812000230458031180d0280604800701c0d018120200b045c0301c0d0480008ce0701c0d76c0604800045cfc00c0703406024007
  | 7, 3, 11 => 0xcd401c7e01812001c0000c0d13c1200103601c0a0181214800045e2f00c070340604800700d3101c8203406001c032b806048890000b7208760340604800045c0301e2e0181200026701c0d77c0604800045c0301c820480008c26700e2d01c0d01812001c0301c0d0480008cc2700c0d0180003c2302dc07034d60180003c11733c07034061480008dc1a1940703406048007
  | 7, 3, 12 => 0xc078c40d01812001cfc00c530340604800700c070340a0000f08dccf00c071b00604800700cba01c7e0480008dc1700c350280604800700c0703406048008c1c174c4070340604800700c070341200023329c0311807034060480071a80301c0d01812001c0303406048005a80b700c071146901812001c1a00c5e0344f04800700c070d8060480008dc037fc07034060000f7
  | 7, 3, 13 => 0xc070580a0180008dc07034120007f08c11700c070d40a04889001c0301c78018120001e700d55034060480002dc07034060486800011700c0d0194f0480002dc031d0072880604800705c03028060480008dc0301e320341200023700c070580d018fb001cb200c070d40a048007068030340604800459c6500c070480008c26700c070280604800089c00034060480802c116
  | 7, 3, 14 => 0xc590340604800341c071340d0180003c11700006048000980b04586500c070341200023700c070340003c23045c035b4070340604800701c0d7000604800045c0301c59028060000f700c070363301812001c0302806064122e400700c072c40a01812001c0301c0a048890002370693101c0d01812001cfc00c070181200026701c0d0ac0604800045c0301c0d018122e4087
  | 7, 3, 15 => 0x180070340604800045c07034120002317011700d2d01c0d01812021c0301c0d1e08900026705c0301c0602400099c070341200023044a87000034440a0480008d81700c0d028060240070000301c0003c2309986500c070341200064700c80034060480008dc0302878018120000b70680301c0d42012001c0301c0d028060a000701c0d0181200103045c0301cae018120000f7
  | 7, 4, 0 => 0x1c0d0181202023045c0000c070d40d0000f600c59034120002302dc0301c0d0181200216700c070340661412001c1a00c072b80604800700c0703406048005d1c0d018120000b30811701c0d0183922400045cfc00c070340604800700c07164580497c001c070341200023044ea700c070347806489001c032140d018120002374480301c0d01809001c1a00c0701812001247
  | 7, 4, 1 => 0xc071040604800131c1a01c0d0641214800779c0301c0d0480008dccf01c0d0181914800705c030280604800131c07034780180003c11700c078d00d01812001c0301e2c0341904800700c07208580480008dc034287603406048007068032e80d018b9001ccf01c0d0185200026700d110280604852001c0301c0a0183904800700c07034060a000045c0301c0d018124f4007
  | 7, 4, 2 => 0xc071140a0480008dc0301c0d0181202067700d3101c0d0480008dc0301c0d0000f08cca700c4601c0d0180003dc6a00c07034060000f700c0d0180003d6a02dd1200c070340604808700c460341200023585c0000c070340600034600c0d450060480002dc0301c82018120019b701c0d35812000113a1c0000c070182800026600c071b00604800045c03034060640003c0b7
  | 7, 4, 3 => 0x8d40301c0d01812001c1a0c40d0181200011700c5e0347813c12001c0301c360181904800700c07034060000f585c00448071a41200023600c06048890002602dc0301c0d0181215811700c071a40667812001c07018120002309811700c37034060480020dc0301c82034060011570680301c0d048001fdc03034060480002db572080d018120000b045c0000c070180003c516
  | 7, 4, 4 => 0xc5e01c1200023099c070d40d0181200011701c0d0180003c0b045c0301c0d018120200f705c030340604800511c0301c0d018120012371a91201c6901812001c1700c070340604808700c07028060497c001c03350070280604800733c070340653c52001c0002806048b90001160680301c0d01809001c0301c820340003c23700c0701812000bf099ccf00c070580d018007
  | 7, 4, 5 => 0x1940301c0d0000f08dccf00cae018120000b700c077240d0480008dc0301d9c0181200026700007034d6048003a191201c690181214800700e3701c0d01812001c0301c068d8120002670002e00c0a01812001803878070340604800700c070181234c00099c0301c0d35812000a8701c0d018c604800045c032e807028120002371800301c0d17c12001c1700c0a01819048007
  | 7, 4, 6 => 0xc071040d01812001c0301c0d1e0582240071940301c0d06412001c0301c821a40614800700c07034d601812021c1a00c070340604808700c0703412000238e9c0703406048001901178e40301c0d0480008dc0001c0d1e08900011600c07034064dc12001c0301c0d13c0003c23700c070580a01819001d1201c0a0181200011700c078e00d01812001c0301c822c406048007
  | 7, 4, 7 => 0xc070181200023079c07028060480003c1170000d0180003c0b04580301c0d6700604800700c5e0344f0480040dccf00c070d40a0480070680703419048b9001c1701c0a0181200011700c07034068d812001c74034060480004467700c070347845089001c03034060480002d1673f00301c0d0180003dc0301c0d1e10804800700c5e01c0d0480008dc037250603406048007
  | 7, 4, 8 => 0xc073580604800099c0301d7d0341200023700c0703406048008f1c0000c071f81200023600c072b87801812001c0301c0d018120023b700c070340613c28001ccf01c0d0185814800701c0d0181202026045ccf00c0702812000237180031780d13c12001c0301c0a0181200132700c070c40d0480008dc032140d0181904800700cd501c0d0480008dccf00c7603406048007
  | 7, 4, 9 => 0xc0a018120002302dc0006807034190a000601c0a3580604800045c0301c1603406000117068070280604800045ccf00c0727c06048007000071a406048001b9803118071640d04800700d0a034060480002dc0001c360181200011626c0301c0a01812001c00028060480004467601c0d0181904808045c171d00d0181200011700d1101c0d1e089001c0301c0102812000237
  | 7, 4, 10 => 0xc070341200023455c0001c0d06412000a8600c070345f0480008dc0703406048000444c733c07034060e400045c1a01c0d0d8190480070001702806048000458001d00d0181200067600c07208450480008dc0000c072088400023600c45034060480002dccf00c0d018520000b700c760340667812001c032980d018120000b700c0703406048008f5c0301c0d0480008c837
  | 7, 4, 11 => 0x1a80301c8201884001c0000c7603406148006000030c40d0480008d80301c4d0340604808701c060641200026045c0301c0d7301200023700c0701812000268f9c0301c0d3580604800700c5e1180d01812001c07035c50181200011700c077180d0480008dc0301c1501812000a8701c0d0bc1200023045ccf44407034061480073c51200c0a01812001c07034062a812000117
  | 7, 4, 12 => 0x1c0d0180003c23045c0301c0d018120024074481a01c0d06412001c0301e2c0341222400700c07034360180003dc0000c071b0060000f600c070359101990001dfe01c0d018120001174480301c060000f099c0301c0d76c0614800700c070740d01812001c0301c0d018120023f700dda01c0d0480008dc032b8060480002c117000070580a018000458036240703406048007
  | 7, 4, 13 => 0x1c0d0181904800045c03208760340614800705c030340a0180003dc07034390486b00011700c310340604852001c030600d01812000a8700c0703406048008f9c6501c0d018120006471780d018120000b045c03034060480002c57700e4301c0d01812001c0303591018120000b700c070480008c26909c038800d018120000b701c0d01a4104800045cf105c0302806048007
  | 7, 4, 14 => 0x171340d0480008d80703406048005a811700c0703406048001c1c0301c0d0482800023700c5e01c0d0000f08dc034440a018120000f700c07034060f812001c03164850341200023700c760340604800045c002140d018120001169100301c0d01812001c0301c0d018121ac00700c07034120002374dccf00c06048000980b700c070d40a04800045c1700c070180003c267
  | 7, 4, 15 => 0x680301c4301812001e4600c07034060480071a80301c0d01868001c1a01c0d064120000f705c4d0340604809001c0301c0d1e00604808700c070340675012001c032bc072080d018007914070340604800045c0301c0a0480008c11700c07034060000f19dcfc00c071f80604800705c1a01c0d06412001c031780d13c1200023700c07034123940008dc0301c3601812224007
  | 7, 5, 0 => 0xc070181904800079c031d00703412000237068034440a01812001c1a00c070180003c26701d550340604800045c070340653c1200011701c0d0185804808045c1a00c070181200087700c071645804852001c0301c0d4800604800700c07028060000f4c9c1700c0a0181222400700c070341200023909c0301c0d0480008c6e700c07034060480091dccf01c0d45006048007
  | 7, 5, 1 => 0xc0d018120200b045c0373807034060000f71940301c0d04889001c1a01c0d018120007f700c5e01c0d01828001c6000c070340602400701c0d01a4a04800045c0301c0d62c1200023700c0777c0604800099c0301c0d01a4904800700c072740d0480008dc0301c0d920060000f700c070580a01889001c0301c0d01a1004800733c0330c0d01812001c171340d01812148007
  | 7, 5, 2 => 0x9340301c0d01812001c0303406678120000b700c070340677812001c0301c31034060a000700c07034d60180003dd1201c69018120000f700c070280604809001c0000c0d018090000b600cd40348a01812001c0302806064120000b7444070340604808045c0301c0d4201200023700c070340604800931c07028780181200011700c0792c0d01812001c0301c0d018120200b7
  | 7, 5, 3 => 0x1c590341200023045c0301cae0181200023700c079500d01812001c07034060480004653700c07208690180003dc03630070340604800700c07018121a000099d1200c070181200194700c070340604800949c03944070340604800700c850340604889001c0301c0d0181200250700e4f01c0d01812001c0311807028060480071a80301c0a01812001c0301c0d018120024e7
  | 7, 5, 4 => 0x1c0d018190000f045c0000c0d018120200b600c07388060480008dc1a00c5b0340604800700cba034062e40008dcfc00c071380604800701c0d0180003c26045c0301e55034060480074481a01c6901812001dea00c07034120002373f0171340d01812001c03018120002602c11700c072080a0480008dc07034060488902011700cba034060000f02dc0301c16028063ec007
  | 7, 5, 5 => 0x3c4070340604800045c1a01c4d03419048007000030c40d0182800180000c0a0181202400601c0d0180003d6a045c0301c0d0180003c70700c0744c0606412001c0301dc91a40604800700c07034060480095dc07035140181200011700c07018120002640dc070341200023044e8700d8f01c0d01812001c070ac0a0181200011700c070349101812001c0301c0d01812002567
  | 7, 5, 6 => 0x1d00d018120000b045c0301c0d01a580480072800301c0d0480008dc032bc073fc0604800700caf01c0d0480008dc031184d0341200023701c060488900026045c072080d0183900011700007018120001e04580301c0d048001fc237000032b8060000f02d86000c070181200026700c0703406001325a9c0000c460280604800600c82034061480002dc6500c0702812000237
  | 7, 5, 7 => 0x33c03034060000f02dc03034060480002e5a701c0d8440604800045c0703406048000465970680301c0d018001c1c1a00c07034280002370680301c0d0183e001c07034f90181202011700c07034060240008dc4201c0d0181200011700c070580d0480008dc0303478018890000b700c5e0341913c12001c1700cba0280604800700c070342b01812001ccf01d0a03406048007
  | 7, 5, 8 => 0x31d80d0180003d80301cb1018120006e779c070340606412001c6000c070340604800700d110287801812001c0301c780180003c26700c070341243c0008dc0000c070d40a0000f600c0703412000232a1c00028060480002c11600c0d01812000e002dc9e00c070341200023796c0301c0d01812001c0301c0d018120010373f00301c0a01812001de500c0703412000237
  | 7, 5, 9 => 0x301c0d0180030180000c0a13c120002360000301c0d018120f580301c0d0287822400705c0301c0a01809001c03034060000f02d44700c5e01c6c0180003dd1201c930340604800700c07034060e489001c0000c070280003c2364480301c690480008dccf00c070d806048007068070347806412001c0301c0d76c060000f700c0703412000233a9c0000c070040d048006
  | 7, 5, 10 => 0x68030c40604800099c0301c630340604800700c071a4060480020dc0000c073100a0180060000301c0a018000d180301c0d018120202370680301c7e01812001c0302806048b900011700c07035760480008dc037a0070341200023701d180340604800045d4500c0703406048007068031f40d01812001c0301c0d018120025c733c0714c0d01852001c070181200026650117
  | 7, 5, 11 => 0x680301c8201884001c030280613c1214800733c0301c1602806001c0301c06048890001e733c070340a01852001c0301c0d35812000e8700c07034060bc00329cba01c0d0181202011700c077186901812001c0320876034060000f701cb10341200023045c030c40d018120000f700c0d01812000ca02dc0301c0d018120025e700c070340604800975c1733c0302806048007
  | 7, 5, 12 => 0x1700c0a0180900180301c0d244060000f700c070366101812001c070d40a0181200011700c07034060000f959c07034069801200011700c077ac0d0480008dc0301cae0181904800700cba01c1d01812001c1a01c0d064120000b70000301c0a01828001807034061600003c11701c0d0181200194045c0301c063181200026700c070347822400045c0301c0d018120025f7
  | 7, 5, 13 => 0xc078e00a01812001c0302806048890000b7068070341936c12001ded00c070341200023701c0a0181200023045c0301c0d2281200023700cba03406064b9001c0301c06048001902670005e0344f0480004580301c59160120000f701d0a0340604800045c031180d0480008c0b7448071a47801812001c0000c071e08900026600c070340602400131c070341200023044f57
  | 7, 5, 14 => 0xc070366301812001c071140d0181200011700c0d048520002302dccf00c850340604800719403034060480002dc070341904800044e8700c0d0180003c0b045c0000c0a01812000ce600c070340604800989c0301c0a01812000bf733c070340614800045d3300c070340604800705c4d034060480003dcba01c0604800098117298070340604800045c1a01c9303406048007
  | 7, 5, 15 => 0xc07034060000f40dd1201c69018121a000700c0a018120001119dccf01c0d0181202011700c5e01c0a0480008dc075c40d018120201170680301c5916012001c0000c060000f0980b600c07035c00180003dc0033c070185200026600c073203503412001c0301c0d0bc5200023744407034060000f045c07034390480008c11700c070340631812001c600680703419048007
  | 7, 6, 0 => 0xc070340003c23171c0301c060480009a67700c070340606409001c0301c69018120006e701c0d0181202170045c03178071140d04800705c1a1340d01812001e6600c0703406048007034060480002c113a9c0301c36018120001170001a034190480002d8030340613c1200103700e6501c0d01812001c0301c0a0181234c00700c070580d018000d1e6400c0703406048007
  | 7, 6, 1 => 0x2500301c0d0480008dc1701c66018120001172800301c0d01828001c0301c0d06412000a872500301c0d31812001c1700c0a01812000117068030c44301812001c031d00d0181200067700c0d0180003c0b309c07035910181200011700c0703412000232cde2001c0d0181200011700d7d1d80d01812001c0301c0d1e089000ca71800301c0d0180003dc1a00c07034190a0007
  | 7, 6, 2 => 0xc07034060480099dc031f40d1e00604800700c5e0344f04889001c0301c2f0480008c26701c0d1a41200023045c0301c0d0181202026701c0d9a80604800045c0301c06048000984c700c070580a01800045c030340a018120004c779c03034060480002dc07034069a41200011700c76034060480020dccf01c060480009811700e6801c0d01812001ca000c070354f048007
  | 7, 6, 3 => 0xc070340653c52001c032080d0180003c0b700c070347813c89001c002e80d018b900011600c07028d601812001c070340a0181202011700e6b01c0d01812001c0301c0d01828000a8700c070340669812001c0301c930341200023705c0301c0d0188b001c0301c0d0181904808705c031d00d01812001c0001cae0181200011600c071f87801812001c034c40d018120000b7
  | 7, 6, 4 => 0xc0d0480008c0b339c1700c4d0341200023700c070342f0480008dc1a01c0d0641200023700c4d0340617c12001c0000c071040604800600c850340604800045c0301c0d018120004c733c0301c0d01839001c0005c0302806048006068030c40d0180003dccf01c0d0181200011700d11028060480008dc0301c060000f08c26700e6c01c0d01812001c0001c0d01812154116
  | 7, 6, 5 => 0xc850340604800381c072c40604800044f5701c530340604800045c0001c0d0180900011601c0d018120007f191c07028060641200011700c07034063180003dc0703406048005101170000301c58048003818cf01c0d0184f14800700c07018120016a099c0301c35034060000f700dc9034060480002dc030c40d1e0060480074cc0301c0d0180003dc1a00c070340622c007
  | 7, 6, 6 => 0xc072b80604889001c0301c591e05804800700c075540604800099c0301c0d0e4121ac00700c070194f04800099c0301c450480008c5c700c07034060000f191c03178a60344f04800700c071640d0480040dc1700c820280604800733c0301c0604800079d1200c07028060000f700c070340690412001c0001c060480809811601c0d0199e04800045c0301c0d01812000507
  | 7, 6, 7 => 0xc0a0184f0480003dc0301c0d4c01200023700d7d034060480002dc00068070d81904800600c070342f000232fdccf00c0a018120000b705c0301c0a0180003dc07034122100008c11705c4d0347801812001d1201c69018120002373c40301c0d01809001c0303412000232fc0b72e80d0184f04800045d1201c69018c604800700c07018123902666dcba01c0d0180003c117
  | 7, 6, 8 => 0x1c0d35806048003a1c1a01c0d01812000e8700c0767c0d01812001e6d01c0d0181200011700c0703406048e466dc03034060480020c0b701c820340614800045c0000c070740604800600c075540d01812001c0301d7d0359e04800700c070340653c12001c0301c0d01858048087000072c406048003d58070362a0181200011701c0d04889000113a1d1200c0d0480008c0b7
  | 7, 6, 9 => 0xc071641200023099c037180d018120000b705c03034120002302dc072080d0181202011700c0d018120000b455c1a00c0a0184f04800700c0d0185f0480002dc0301c0d01a4a04800701c0d1e00622400045c1a00c07028060000f700c7101c0d0480008dc6000c31034060480070000301c360180003d80000c460341200161600c0703406048009bdc0301c0d01a6e048007
  | 7, 6, 10 => 0x1c0d01812000e0045c0301c0d0bc0003c23700d1101c0d01812021ccf00c07034060013272500301c0d01828001c0301c0d0181200271700c070340681012001c0301c0d0180003c4c700c0703406048009c1c0301c0d048005b82370001700c0a0180003d9ea01c0d0181904800700c07018120002621dc0301c0a77c0604800700c0d0480003c2302dccf01c0d0180003c117
  | 7, 6, 11 => 0x1c0d0184f04808045c0301c060000f5a826700c07018120001e045c07036730181200011700c074500604800099c03304060480002d4479c80301c0d01812001c0301c660181202400701e2c0340604800045c1a01c0d0641200026700d110280606412001c0301c060640003c26700c5e01c0d1e089001c0301c0d04889000a8700c07035c50180003dc0000c0719812000236
  | 7, 6, 12 => 0xc07034060480021dc0301c0d0181222408700c071f8060480008dc031780703412000e0700c071640d0480008de7601c0d0181200011700c07034060480094dc0301e750340604800701c820181200026045c1a00c0d0480008c0b706807034d604800045c0301e7403406048007180171340d01812001c0301c59034c604800733c031780d13c12001c070340604800308117
  | 7, 6, 13 => 0x68070340606428001c00034fe0181200011600c075540616012001c03028060480002c11700c070480008c2666dc0000c072741200023601c0d01a7704800045c07034060480032811700c0d018120a00002dc031780d0180003c0b733c5e01c0d01852001c0301c0d0182d04800700c070280604868001c0703406048083e011700c075f40d1e089001c0301c6601812148007
  | 7, 6, 14 => 0x33d3101c0d01812001c0301c0d0181200279700c0d018120000b1b9c0301c820188400023701e320340604800045c0301c0d01812001b3700e7801c0d01812001c0301c1602812000237068075540d06412001c070340a0180003c11700c070351401812001c0000c85034060000f600c0703412000233a1cba01c7e0181200011700c070ac0a01812001c0001c0d0181241c116
  | 7, 6, 15 => 0x1800301c0a01812001c039ec0703406048007448071a40606412001c4601c0d0480008c11700c31034060480008dc9e00c070281200023700c74034060480002dc032bc4d034060480072800301c9f01812001c0301c82034060e400700007034060200f04580301c0a0181200103700c0703406048006d9c0301c0d01812001b5701c0d01819048002a1c039e80703406048007
  | 7, 7, 0 => 0x194070340604800045cb200c070340604800701c0d0480008d61045c0382c070341200023700c0d019d60480002dc1700c5e0280604800700c07035ba01812001c0301c0d018120027c700c070340604800965c0301c0d0480008d9b701c0a0181222400045c036e4070340604800700c07034f901812021c0301d55034060000f70000301c010281200180301c0d0194f0000f7
  | 7, 7, 1 => 0x5080301c0d0480008dc0301c591601200023700c073201603406001c004440a01812000116000070180003c2604580301c630280604800733c0301cae01812001c6000c070340622c00700c0d019080480002dc03034060000f02d15700c070d40d04800089c1a00c0d018120004b73f00301c6601812001c0301c0d01812001bc701c0d0485200023045c0301c0d0180003e6f7
  | 7, 7, 2 => 0xc074280604800099c03350072f0060480071640d018120000b045c1a01c0d0645804800700cba01c820340008dc0301c0d018120027e701c0d01839000113a9c1700c071980602400700c07164060480066dc171340d0181200023700c5e0344f04800045c070367d0181200011700c0a1e00613c12001c0301c0a1e0060000f700c070340003d6e08dd1200c0703406094007
  | 7, 7, 3 => 0x5c030280617c12001ccf00c0701852000267068030c40a01812001c0301c590340003c23700c0d9fc060480002dc032e8070340604808705c0301c06048001c9c03298070181200026701c820185804800045c0301e75034060000f705c0301c0d01825001c0301cb10341200023700003304060480002d80301c0d0181200217700c070359101852001c0301c0d01812001167
  | 7, 7, 4 => 0x680301c360480008dc0301c0d0480008cf5700c07034780bc0008dc0301c7e018190480074c4070340604800045c0301c0d2441200132700c07034063ec12001c1a00c0d064120000b700c0d1e0120002302dc5e01c0d01812020117280070351401812001c0d018120000b044e8700ce90181200026651c0301c450181200026705c0301c0d0182d001de701c0d01812000117
  | 7, 7, 5 => 0xca601c0d01812001c072080d0180003c11700c070589a03406001cf100c07034060000f700007034060e4003a980301c0d0181200281728003034060480002dc0301cc80d40a04800700caf034060480002dc0301d0a0340604800700c0d018120007f02dc035f4850340604800700c070280631812001c0301c0d450060000f7a000301c0604800099c1a4440703419048007
  | 7, 7, 6 => 0xc071640d01828001c0001d180181200011600ce90340604800651c0301c0a0181200064700e2001c0604800099c0301c450340604800701c0d048b900023045c1a00c0d018280000b700c0703419048003a1c0301c820340600132700d110280604889001c0000c0d0181200116600c070580a018000d1c0000c070180003c1e600c070d80604828001c0000c0702878224006
  | 7, 7, 7 => 0x5c4d0340604800131c6a00c075d80604800700c072b80604800045ccf00c070340604808701e840340604800045c0301d710340604808700c0d018120000b2a1cba01c0a01812000117068070341904889001c5e01c060480009811700c070340604800a0dc0301c820181921000700c07034390480008dc0301d91018120002670680301c0d01812111c0301e8203406048007
  | 7, 7, 8 => 0xc070340667852001c032e80d018b900011700c0703478018005a9c07036860181200011700c0714c0d01852001c0000c0a0180003c0b600c07a140d01812001c0033c070280614800600c0703406048085c1c03034060480002cea701c0d0184f0000f045c030c40d0181904800701dc90340604800045c07034190480008c6470b80301c0d0480008dd1200c07034060483a7
  | 7, 7, 9 => 0xc070366a01812001c0301c66018120000f700c071641916012001c0301c0d0497c00023700c0787c0d0480008dcb1034060480002c1176540301c0604800099c03350070341200023700c5a01c0d01812001c0301c060000f09994700c070740604800455c0301c0d048007c023700c07034060480015dc0301c0d6440604800700c0d0480008c0b40dc0301c0d01812154117
  | 7, 7, 10 => 0xcba0340604800309c0301c0d0280604808700c070280604800131c075f40d01812000117000071f8060480004580301c0d0180900011700e8701c0d01812001ca000c070347822400700c6101c0d01812001c0301c591141200023733c070280604800045c070c40d0181200011705c4d0340606412001d1201c690181222400700c074280616012001c0703412000232fc117
  | 7, 7, 11 => 0x6540301c0d01812001c0301c0da200604800701c0d0181200083045c0301c066781200026700c07034910000f4c9c0000c070340604855600c07034061b412001c1a00c07198060480070000301c060240009980301c0d0180003d947000030340a01809001807034120002304467700c0702806048c7001d1201c0d0480008c11700c070282f0480008dc0301c0604808098117
  | 7, 7, 12 => 0xc0a0184f0480008dc0d018390480002c11701c0d0181200115045c070340617c1200011700c07028060000f08dc0301c0d0180003e81700007208062100004581700c07034060001f701c0d0181200011501ca033c0703406148007000031780d13c0003d80301d0a034060000f700c740340604800131c0301c010340604800700c070340604800a25c0301c35028060000f7
  | 7, 7, 13 => 0xc07034120013208dc037dc0703412000237068ba01c0d06412001dda01c0d0181200011700031034060480004581a00c07258060480071d0070340604808045c0301c45034060000f701c0d0480003c23045c032980d0184f0480070680301c3606412001c032e8070180003c26700ca601c0d0180003dc0301c0d018a504800701dc60340604800045c1701c0d0480008c117
  | 7, 7, 14 => 0x1c060480009a42045c0701812000260446e700c0d018120000b2cdc1a00c070d8060a000700c4601ce20480008dc032e8460341200023700c0702806048005a9c1a01c0d6441904800700c5e01c0d17c12001c0301d7d034065f00070000301c060480809980301c0d0199e0480072800301c3601812001c0000c0a018120004c600c072c406048003d5c030900703406048007
  | 7, 7, 15 => 0xc070d806048002a1c7401c060480009811725003034060480002dc1a00c0703412000bf7748070340604800045e8b00c07034060000f733c070357601852001c0001c591601200011600c240340604800381c031ec0d1e00604800706803034122240002dc07034d60480008c11700c072080614800099c0301e8a03406048007068070341200023045c0001c0a01812020116
  | 7, 8, 0 => 0xc07035db01889001c1700c07198060000f700c070340604800a31c5e0340613c1200011700c070340003df008dc07034060482800011700c0d0181200144309c5e01c0d0180003c117164850340604800045c0301c780188900026700c07035910180003dc0303412000231900b700c075540a01812001c0301c0a0194f04800700e200340613c12001c1700c1602806048007
  | 7, 8, 1 => 0x49403034060480002dc0301e320340614800701c0d0181200242045c0703406048000446e700c070181200026381c1a33c070341904800700c07034690000f08dc0301c0d018120028d7000030900d0181200180301c0d04889000e8700c070347822889001c0324c0d018120000b705c9e00c0a01812001c037fc070341200023733c034440a01812001ccf00c070180003c267
  | 7, 8, 2 => 0xc070340604907045c03034fe0181200011700c9201c0d0480008dc0301c0d018120025a700c0d0182f0480002dc1a03406064120000b700c072080d01812021c031c44d0340604800700c310340604889001c0301d7d7000604800700c078ac0d01812001c9400c070340632c0071d0070340604800045c039b407034060480070000301cae0180003d80318407034060000f7
  | 7, 8, 3 => 0xc07034060000f511c0301c0d0184f04808700c071645804889001c0301c0d0180803c11700c070340604800a3dc03350071b006048007448072c40604800045c071340d0480008c11700c0703406a3812001c0301c0d1a4060a000701c0d0190804800045c0301c661e00604800700c071640a0480008dc0301c060480032826700c070340604800381c032e931034062e4007
  | 7, 8, 4 => 0xc460340a0480008dc03178070350804800700c07028060000f5a9c0301c824280621000700c070291401812001c0301c0d0199e0000f700e7601c0d01812001c03028060644f04800705c4d0340604889001c1a01c0d0281904800700c0714c0d0180003dc0301c0d0000f4c823700c07028060640003dc1a00c07034d6048007000033a4060480009991233c071a406048007
  | 7, 8, 5 => 0xc070180003c26045c032e80d0184f0000f700c072080616052001c070340604800045dc70686501c0d0480008dc0301c2a0181200103700c07034069dc12001c0301c0d01812000ca733c0703406148002cdc037dc070341904800701c0d01812020113a9dea01c0d0181200011701c820280604800045c03118070480008c26700c070280604a90001c0301c0d01812020f87
  | 7, 8, 6 => 0xc070d40a04800089c1a00c070d8122240072c80301c0a01812001c0301c0d048090002370000301c0d0180803d803034190480008c0b700e9101c0d01812001c1a01c0d0641200011701c0d1e01200023045c5e01c5903412000117000033a40d018120018077800d0181200011700c070485200023099c6500c070181200026700e2d01c0d0480008dc034440a01812000117
  | 7, 8, 7 => 0x1800301c6601812001c0301cc80580a01800700c8e018120000b309c031c40d018120000b700c070185804800381c0000c070480008c5162500301c3601812001c0301c350341214800701c0604800098113a9ca001c0d018120001170001a01c19048000998af01c0d0181200011700c4601c0d0480008dc6a00c070341200023701c0d018120007f045c0301c451a412000237
  | 7, 8, 8 => 0x4200c0a018120018cf00c7d0340604800701c0d01812000112a1c0301e9303406048007278070340604800045c031c40d018db0480070000301c060480021d8740340613c1200011700c070340604800a49c7401c0d0180003c11706807034060a000045c0000c8e018120000b61940301c0d01812001c003c4030280604800601c160340604800045c0301e3103412000237
  | 7, 8, 9 => 0xa0184f048000458034c4070181200026700c07034060e4003a9c0703406048082f811700007028060000f04591201c69018120001170680301c1501812001c0301c0d0180003ce07a500301c0d01812001c6000c072580604800700c5e01c0d01809001c0301c060485200051701c0d0480008c0b045de700c070181200026733c0301c7e01812001c070340604800170117
  | 7, 8, 10 => 0x3f00301c0d0480008dc1a01c820341904800700c074280a01812001c0301c590359e04800700c070340604800a5dc0301c820180003c26700c074600604800045c0301c0a018fb04800700c0703406a5812001c0301c0d0180003cc2700cba034062e400455c0000c070340604804601c0d5d80604800045c1a01c360181904800700c078b00d0180003dc0301c0da5406048007
  | 7, 8, 11 => 0xc072080d01812011c0301c450280604800700e9801c0d01812001c00034120002302c11633c0301c0a01852001c1a00c180340604800700d3101c0d01812001c0301c0d0180003cca700ca601c0a01812001c0317807034060480870000301c45048001718031180d01812001617250032140d01812001c03034060480002ce8733c030c40d01812001c0301c162680a018007
  | 7, 8, 12 => 0x68070341913c12001c070348a0181200011700c07198060480008dc0000ca7018120000b600c07034060b400131c0000c070342f000bf605c0301c0d0240008dc0301c820199e21000700c078c80d0180003dc0324c850340604800700c070340617c09001c0301c590340632c00700c077240604800099c2e01c0d0181904800700007034062a8000458032e8071f8060000f7
  | 7, 8, 13 => 0xc070340003c23585ccf00c071380604800700c0a0184f04889001c03880070280604800733c0301c0d018120e1c0301e840340604800705ccf1340d01812001c0301c0d0480008cce703406048520000b045c0301c0da68060480070000703406148002cd80301c0da64060000f700c4601c0d0000f08dccf00c530280604800733c0301c5916012001c0301c0d01852000837
  | 7, 8, 14 => 0xc07034120002348dc0301c0d01a9e048007000034440a0180003d80000c07034060f800600df701c0d04889001c0301e9d0340604800700c071640d1e089001c0301c0d01a9c04800700c070480008cbf099c03a6c0703406048007178070280604800045c6500c07034060000f700c071f80604800045c0001c0d0181231411600c070299101812001c030287822806048007
  | 7, 8, 15 => 0xc07274060480008dc0000c0703489000ca626c0301c1603406001c6501c0d01812000a8700c075f40604800099c0301c0d018120023a70000301c0d018001c180000c0703428000236
  | 8, 0, 0 => 0x1700c070341200023700c075f4820340604800800c7101c0d018190480080000301c0d018120011570000301c0d0185f0480070000000c07208062100061a91200c07034060480080000301c0d0181200083700c5e01c82034060480080011200c07034120002370000301d7d034060480070000000c071f806048006000cf00c070280604800700c07034691e0060480080000301c0d0480008cbf700cd401c0d1e006048008
  | 8, 0, 1 => 0x317807034060000f700003164850340604800700c071640d018190480080000000c07164580480060001a00c0703412000237280cf00c07034060480080000301c060480009a42705c0301c0d0181214800800c7401c0d0181200011800c072080d018120008380000376807034060480070000000c310340604800605c0301c0d018120240080000301c0d0480003c2374480301c0d018121480080000301dc603406048007
  | 8, 0, 2 => 0xc071340d01812148008001ea00c07034060480070000301c8202806048007000071640d0181200011700c0703469018120002380000301c4d0341200023700c0703406065540480080000301c0d019080480073f01700c070340604800833c0301c0d5d806048008000031d007034060480070000301c0d018120006e70680301c0d018121480080000301c0a01812000117000031780d0184f0480070000005c4d03406048006
  | 8, 0, 3 => 0x4480301c0d018120000f80680301c0d0d8060480080009e00c070340604800705d1200c07034060480080001a00c07034060a00070000301c160340604800733c0301c0d01812000b38000a000c0703406048007000032bc07034060480070000301c0d018120007f700c070340604800044ea80001a00c07034190480070000301c0d1e01200023700003178071640d048007000070340604800044e870680301c0d018122e4008
  | 8, 0, 4 => 0x680301c0d018120000f805c1a00c07034060480080000000c0d0480008c0b600c070346901819048008000072c40d0181200011700c0703406048520000b805c0301c0d018120000f84481a00c070340604800800c0703406048840002380000000c0a0184f0480060000000c07028060000f60011200c071a40604800700c071640d018122240080000301c0d0480008c0b700dda17807034060480080000301c0d01812000a87
  | 8, 0, 5 => 0xc07034060480008d6184480301c0d1e0060480080000301c930340604800700c07034060641221000800007034690181200011700c4601c0d0181200023800c071340d018120000f80000301c0d0480008c6470009400c07034060480070001a00c07034122240070000301c0d01812000b3700cba01c590340604800800003178070280604800700007034060e4120001170000303406048520000b7000070340604800044f57
  | 8, 0, 6 => 0x11200c0d018120000b700c0703406048b90002380000301c0d0480008c26700007034060488400011700c07034060480003c0b800c0703469018122240080680301c0d1e0060480084480301c0d018121a000800003034060480002cce705c0301c0d1e0060480080001700c4d034060480070000301c0d0182f0480070001a01c0d0181904800733c0301c59034060480080680301c4d0340604800800c070340604852000238
  | 8, 0, 7 => 0xc07034060480008cbf800c071340d1e0060480081801a00c070340604800800c071640d01812000e080000000c071980604800600c070340604800044e8800c07034060641214800800003034060480003c0b70000301c59018120002670001700c0d018120000b700c070340604852000268000031c4070340604800700c071640d018120001180680301c0d018120000b81801700c07034060480080000301c0d06412000237
  | 8, 0, 8 => 0xc0703406064122e400800c072c40d018120001180000301c0d018120019b700c07034060480003c2380000301c0d160120002370009e00c070280604800705c0301c0d0181200023800c0716482034060480080000001c0d0480008c1160000301c16028060480070000301c0d01812000e870000301c06048000999b74480301c0d0181200023800cd42e807034060480084480301c0d018c60480080001a00c0d018120000b7
  | 8, 0, 9 => 0x301c59034060000f700d1101c0d0181214800800c07034060e4120001180000301cb1034060480070000301c0d04889000237000032e8072080d01800700c0703478700060480080000301c0d0180003d6e700c070340604800044f580000344407034120002370000301c590185804800700c0703478018120000b800c0703406160121480080680301c0d0181200023833c0301c0d1a406048008000070340604852000117
  | 8, 0, 10 => 0xc07034780181200023800c5e01c59034060480080680301c0d018120002680000301c450341200023700c0703406064120000f80002e00c070340604800705c0301c0d0181904800800c07034060480003c26800c0703469018120001180000301c0d018390480070000703406048b900011700c071340d018120002384480301c0d018190480080001a00c070d8060480070000303478018120000b705c0301c0d018120004c8
  | 8, 0, 11 => 0xc0703406160120000f8000cf00c07034120002370000301c0d01812001327000037dc070340604800700dda01c590340604800800007034060480003c1173c51200c07034060480080001701c0d0181200011700c07034060488400011800c07034060480008c0b80000703406048000446770011201c0d0181200011700c075f45903406048008000032e807034120002370000335007034060480070680301c0d01819048008
  | 8, 0, 12 => 0x301c0d0281200023700c0703478018190480080000301c0d1a4060000f700c070347801812000268000037fc070340604800700d1101c0d018120000f80000301c0d0180003df073f0032e807034060480080680301c0d018580480084480301c0d0181222400800003034060480008c0b700007034d6018120001170001a01c0d018120001173c41700c07034060480081a8cf00c070340604800800c071340d01819048008
  | 8, 0, 13 => 0xc070d40d04800600cd4178070340604800800c07034060485200011800c0703406064db0480080000301c0d0180003d3270000000c070480008c26600c07034060480008c64800c0703406064120000b8000071340d018120001170680301c0d018122240080000301c0d0480008c1170000301c590280604800700c070340a018121480083f0cf00c070340604800806803444070340604800805c0301c0d01812224008
  | 8, 0, 14 => 0xd1101c0d1e00604800800007034060480002c1171a80301c820340604800800dce2e807034060480080000301c820341200023700c071340d0181222400800c07034784500604800805c032e807034060480080000000c070181200051600c0703478018580480080000311807034060480070006a00c07034060480070000303406064120000b7000070347801812000117448032e807034060480080000301c0604852000267
  | 8, 0, 15 => 0xc070340a018120000f800c0703406048890000b8068cf00c07034060480080001700c07034060240070000000c070340003c23600000034060480002c11600c070340613c12148008000fc00c070340604800705ccf00c070340604800800c07034060641200023800c07034060480008c26800c0703406048b90001180000301c0d13c120002370006500c0703412000237068032e80703406048008448cf00c0703406048008
  | 8, 1, 0 => 0x33c0301c4d034060480080001700c07018120002670001700c0d0280604800700cba01c0d1e00604800800c07034061601200023800c07034060480003c1182500301c590340604800805c0301c0d018120001180000303406048890000b70680301c0d0280604800800007034060480008c1170000000c071b0060480060011200c07018120002670000000c07034060a000600c0703406048000446784480301c0d01812000118
  | 8, 1, 1 => 0x301c0d3580604800705c0301c820340604800800c07034060488900023800003738070340604800733c0301c0d1e00604800800c075540d018190480084480301c820340604800800c5e01c0d018121480080001a00c070181200026700d1101c0d0181200023800c07034d6018120001180680301c0d0181200011800c07034060641200026800c0716493034060480080000317807034120002370000301c060480003c267
  | 8, 1, 2 => 0xc071140d018120002380680301c0d0184f0480080000000cae018120000b600c0703406064580480080011200c07034060000f700c070340a1e00604800800007034060641200011700c070340613c120000f80680301c820340604800800007034060480009811733c0301c0d018120000b80000000c070580d01800600c071340d01812000118000032e80d018120000b700dce01c82034060480080000301c821a406048007
  | 8, 1, 3 => 0xc07034060480002c11800c0703406064122240080001a00c07034060000f700c07034060488900026800003034060480002d44700003178071b0060480070000000c07028120002360000301c0d76c0604800700cba01c0d018120002380000000c76034060480060000301c78018120002670000000c070d40a04800600d1101c0d01819048008000cf00c0d018120000b700c0703478018120001180001700c07034060000f7
  | 8, 1, 4 => 0x301c0d018120010370000301c4d034060000f70000000c06048000980b60011101c0d0181200011700003034060480002c11700c5e01c0d018120000f805c03178070340604800800c072080d1e00604800833c0301c0d0181200023800007034061601200011700c070347801812000ca800c5e01c0d0181234c0080000301c0a018121480074480317807034060480080000320876034060480070000301c0d77c06048007
  | 8, 1, 5 => 0x32080d018120000b700d1101c0d0181222400800c07034060480008c1180000301c0d1e0060000f700c07035910181904800800cba01c0d0181904800800c07034061601222400805c0301c0d0185f0480080680301c310340604800800003034060480002cc2700c070340a018120002380000703406048890001170006000c07034060480070000301c0d0480008c5c706803178070340604800800c07034780184f048008
  | 8, 1, 6 => 0xba01c0d0181200011733c0301c0d0194f0480080680301c0d018120a000800c071640d018125f00080000301c0d018120006470000000c07034782240060011200c07028060480070000301c0d018c60480070000301c35034060480070000301c0d0180003c0b733c0301c0d018190480080000000c0a018122e400633c0301c0d018120002680001a00c31034060480074480301c0d018120006e80000301c060480008c267
  | 8, 1, 7 => 0x5c030280604800600c070340606412000118000cf01c0d0181200011700c0703406048000981180001a00c070280604800700c070340613c120002381940301c0d018120002380000000c070d80604800600c075f40d1e00604800800c070340a018190480080000301c0a018120000f70000000c0d0180003c0b60000033c070340614800600c072080d018120002380001700c070280604800700c5e01c0d1e006048008
  | 8, 1, 8 => 0x2801a00c07034060480080000301c0d018120016a7000070340a018120001170000000c850340604800633c034440703406048008000031780d018120000b70000301c0d0180003c237180031780703406048008001fe00c07034060480070000000c070580a01800600c5e01c0d018120010380000301c060641200026733c0301c0d018580480080000301c0d714060480070000301c0d0bc120002370000301c0d018120004c7
  | 8, 1, 9 => 0x301c0d018190000f72511200c07034060480080000301c0d0180003c2670000301c590341200023700d1101c0d0181200011800c070340a0181222400800c5e01c0d018120002380000301c0a1e00604800700c07034060644f0480080000001c060480009811600c0703406160120001180680301c0d01812000a880000301d550340604800700c072080d018190480080000301c0d0194f0480070000001c0d01812020116
  | 8, 1, 10 => 0x301c06048000999472501a00c07034060480080000000c0a018120000b6000070340613c120001170000301c0d844060480070004200c07034060480072800301c0d1e00604800833c032e807034060480080000301c06048890002670000000c07018120001e6000072080d0181200011700c071640d01812148008000f100c07034060480070000301c0d0180003d6a700c0703406048890001180000301c0d45006048007
  | 8, 1, 11 => 0x301c4503406048007000cf00c0703406148007000032e8070181200026700003298070340604800700c0703478228060480080000301c0a0181200023700c070340613c122240080000000c5e0344f0480060000301d0a0340604800700cba01c0d018120001180000301c350280604800733c0301c53034060480080000301c0d018580000f70000301c0d018120019470000001c0d0180003c11600c5e01c0d01819048008
  | 8, 1, 12 => 0xc071640d018120000f80000000cba034062e400605c0301c59034060480080000000c072b80604800600cba01c82034060480080000301c0d1a412000237000cf00c07018120002670001700c07198060480074480301c59034060480080005e01c0d018120001170000301c0d6440604800733c0301c0d0181200011800003880070340604800700c072090a034060480080000344407034060000f733c0301c0d02806048008
  | 8, 1, 13 => 0x301c0d0488400023733c0301c0d0184f0480080000301c0604800098117000032e80d0184f048007000032e807034060000f70000301c0d0199e04800733c0301c820340604800800c5e01c0d018122240080000000c07034060240060000301c0a018190480070000301c0d018120014470000301c0d018120201170680301c590340604800800c070340a0181200011800c07034690181214800800c07034060480008c5c8
  | 8, 1, 14 => 0xc5e2e807034060480080000301c0d01812000c270000301e2c0340604800700c072080d018120001180000001c0a018120001160000301c0d01812000e07000cf00c07034060000f700c5e29807034060480080000301c0d1e00622400700c0703406064120007f80007401c0d018120001170000301c82034061480070000301c0d8a80604800700cba4c407034060480080000000c070340604808600c072080d0199e048008
  | 8, 1, 15 => 0x6500c07034060480070000301c0d0180003c11700c0703469018120000f80000301c0d0480008d61700cba01c0d018120011580000301c0a0181222400733c03178070340604800800003118070341200023700c07034060bc120002380000301e32034060480070000301c0d028060000f7000032e8071f8060480070000301c0d01812000ca700c070340613c1200011800c071640d1e0060480080000301c8201812000267
  | 8, 2, 0 => 0x317807018120002670000301c0d048b900023700c5e01c0d0181200011800c0703406064126400080000301c82034060000f700000448071a406048006000034c40703406048007001e700c07034060480070000301c8201858048007000031640d018120000b70680301c0d1a406048008000070340604800044ea70000006807034190480060000000d11028060480060000000c070180003c2660000301c0d04852000237
  | 8, 2, 1 => 0x680301c0d018122100080000301c0d0184f0000f700c071640d018120002380000301dc90340604800700cba01c0d01908048008000032e80702806048007
  | 9, 0, 0 => 0x3034060480002d80301c0d018120000b700c070347801812001c0301c4d034060480070680301c0d01812001c0301c0d018120000f705c0301c0d01812001d1200c070340604800700c0703406048b9001c0301c0d018121480070000301c0d0480008d80301c0d0181221000700c070346901812001c0301c59034060480070000301c0a018120018031780703406048007
  | 9, 0, 1 => 0xc07034060000f600c070340613c12001c0301c82034060480070000301c060480009980301c0d0181200011700c070340a01812001ccf00c070340604800700cba01c0d01812001c0301c0d0181222400700d1101c0d01812001c0301c0d0185804800700007034060480004580301c0d0181904800700c070340604800099c0301c0d01812000237
  | 10, 0, 0 => 0xc0703406048006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 84
  | 9 => 74
  | 10 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff8007ffc0000033c3c319e5feafd5af38ccd7bfce003c1cd8f21efca664ffffffff8680540abe3230de10010020f8f8f3f8680540a818d8e218cca664c
  | 0, 1 => 0x57373cafbc31e03e60e0c320af2d7daf80ff07803ffe002a3230d5f50d28250007ff8003ffffffe02001e00000000a8c8c3504004008018d8e21edfeefdd
  | 0, 2 => 0xfffffffffc0540abe3230de10f387f0f80ff07803ffe0033c3c31800000000c8ff03e06bfaa0aaa3230d410f387f00000000797fabf57ffe001e1afeafd5
  | 0, 3 => 0x57373cafbffbff7c1fdffe1fffffffff80ffcf803ffe03ea33cf34100c780f57373cafbffbff7ffffffffffffffffcf0f0c6000000003ffe001fff000000
  | 0, 4 => 0x30f0f39ffffffffc1fc03e1ff0007ffa8c8c35043ce0083ffe00ffff00002a30f0f398680540a803c3ce01a01502aff0f0c7f97fabf57e02001e00000000
  | 0, 5 => 0xb8f8f3d86bcf5febfffffffff01502aa8c8c35043febfd7e03fc1fe50157d5f808007f97fabf57e03fcfe00fff82acf08f3e7940540aaa3230d410f387f0
  | 0, 6 => 0xfff80cfffc00003fe03fc1e00fff800ff0f0c7f97fabf541cdcf21ef0c780fa8c8c35040040082a3230d410010020fff8007ffc000003e3230de10010020
  | 0, 7 => 0xf808007800001f56a3230d410f387f00636388633fbbf77e02001e0000000006373c863339f93c18d8e21edca67dda8c8c357d7febfd418d8e21edce6e4d
  | 0, 8 => 0x57373cafbc31ff7fffe3cffff01502af8fff3f86bffe0a818d8e218cca664cf808007800000003ffffffe1a01502af80ff07803ffff541fdffe1ffffffff
  | 0, 9 => 0xcf08006794000003e03fc1e00f3d000fff8007868000000000000000feafd50007ff8003ffffff203c019e5feafd5f8080078000000001cdcf21effeffdf
  | 0, 10 => 0x7cf0003febfd418d8e21edca664c06363887b7fbbf77e3ffcfe1a01502afff8007868000002a3230d41001002007f00007fc000000c3c30c61a010020
  | 0, 11 => 0xcf0f0c6794000003fffc31ffffeafd5f80fff7803ffffd4c003c0600015000fff8007ffc000003fffff1ffffff800ff0ffc7f97ffff57203c01800fea800
  | 0, 12 => 0x794000003e03fc1e00015000fffffff8680540a8c3c3ce61a01502aff0f0c7800000003ffe033fff00000affff3cfffc01402bfffffffffffffff
  | 0, 13 => 0xffff3cfffc31e03c0000001e50007d5cf08006794000003e03c01e00fea8008808004797fabf57ffffffe1afffffaf80ff07800054002a3230d410f38020
  | 0, 14 => 0x57373cafbffbe03fe32001e10000000f80ffff803ffffffffe001ffffeafd5f8c8007fd40000001fc03e1ff00002affff0c7ffc0000015cdcf2bef0c780f
  | 0, 15 => 0x30f0f39fffffffffe02301e00f38000fff8007ffc00000018dcf200800500affc8007fd40000000018c0000feefd0f808007803ca1f43bf3f3ddf5ffaff5
  | 1, 0 => 0x7f00f87fc001ffc1fc0301ff000000ff08007f94000002a02301400f3800007300c87bc00003fe33fcde10fffff0f80ffcf803ffe02bffe30dfff010020
  | 1, 1 => 0xa8c8c35043ce1fc3e03ff1e00ffffd5f808c0780004000018dcf218cca764ea8c8c35043ce1fc3bf2001df50000008808004003ca1f401cd8f218cca664c
  | 1, 2 => 0xa8c80057d7fabf57e03fc1e00fff800fff8f3f8680540abfffffffffffffffff0ffc7800054003ffffcfffffff82adf3f3cefbffbff7ffc2001fe5000000
  | 1, 3 => 0xf80ff07803ffe003ffffffe1a01502af8cff37843ffe083e32001e10000000fffffff86bcf5febe3230de10010020f9c8c379cc0440895cdcf2bef0c780f
  | 1, 4 => 0xf80ff37803ffffc3fffc31e1a000000c80f00600000000018dcf218cfeefdd27f0cf97fc041fffe02001e00fea800d80f306803fbe003fffffffffffffff
  | 1, 5 => 0xfff8c37ffc040083e03fffe00fffffff80ff3f803ffffffe03fc1e00ffffd5f808007803fabf56a3230d410ffaff0a8c8c35043febfd4000000000000000
  | 1, 6 => 0xf80ffff803ffe0bc1fc0301ff0007d5c80f306003fba0001cdcf21efce7e4f000000079430a017ffffffffffffffff80ff07f97ffff5418dcf218cce6e4d
  | 1, 7 => 0x20c0c3104004008018c0001ed000000f808c07803fea003e03f01e00ffa8000007f00003ffff57ffe30dffff387f0a8c8005040000003e3230de10f387f0
  | 1, 8 => 0xa808005003ca1f433c3c31800fea8000636388633eb9f73fcfcf3fef0c780ffff8007868000000001c30000feafd5f80ffff803ffe0a95cdcf2bef00500a
  | 1, 9 => 0xfffffff86bcf5fe800030c000f387f0f80ffff803ffffe818d8f218cca664fa8c8c35043ce1fc040c0c220a00500a20c0c31040040083ff3f3dff5ffaff5
  | 1, 10 => 0x6363886332999333c3c319e5feafd5fff8f3fffc0540abffff3dfffffaff5a8c8005043ca1f401cd8f21effeefdfff0ffc7f97ffe000001ff0000ffffd5
  | 1, 11 => 0xefcfcf77d40400801fc03c1ff0007f5cf08006797fabf5418d8e21edfeefddcf080060000000000003ce000ffffffff0f0c7f94000000001fcc000fffff0
  | 1, 12 => 0x7f00007fc001f57e03fc1e000d7800a8c8c35043ce00801cd8f21edca67ddffff0c7ffc30a017e023c1e00015000cf380067b400000003c00e01a00002a
  | 1, 13 => 0xdf38006fbc000002a32001410000000f80ffc7803ffe01418d8e218cca764ef80ff07803ffe014000000000f287d0fff80ffffc0000a80000001e5feafd5
  | 1, 14 => 0xf80ff07803ffff42a320015f50000000000000003faa003ffe30dffff3802007f00307fc001fc3e03fffe00ffffffffffffffffffe0a818dcf218cca664c
  | 1, 15 => 0xf808c07800040003e02001fe5000000f80f0c7803fabf57ffffffffff3d7fac808006003ca1f401cd8f218eca664ecf3f3ce7b7fbbf741818201e5feafd5
  | 2, 0 => 0x636388633fbb933e02001e0000000007f00387fc0000abe02001e00f280000000f380000540a818d8e21edfeefdd07363c87bf39b93ea3230d410f387f0
  | 2, 1 => 0xa8c8c35040040083ffe30dffff387f0f8cff37843ffe08018d8e2008f2c7d806373c8020010023e33fcde10015020f808f07803cf40033c20019e5f287d0
  | 2, 2 => 0xf808007803ca0000001ffe000ffffff00073c800031e03fbf3f3dc10010020f80f007800000003ffffffe1afff82afffff07fffffe002a3230d410ffaff0
  | 2, 3 => 0xf80ffc7803ffe003e02001fe5000000f80e307803fba00018d8e21edca664cf9c9c779cc14608fffe0c3fff00500affff0c7ffffaa003e03fc1e00ffffd0
  | 2, 4 => 0x63638863b29993bfcfff3feffff80ffffffff86bcf5fe81fc03e1ff0007ff30c0f318400540801cc0321ef0007dfcf0f0c6797faa0033c3fff9e5ffffff
  | 2, 5 => 0xefc8c377d40400833c20019e5000000fffe38fffffbbf77e33fcde1001502020c7ff9043fffffea3230d410f387f0ff0ffc7f94054003ffe001fff000000
  | 2, 6 => 0xa8c8c357d7febfd41fc03e1ff00002fcf3f0ce7bffabf7c1cd8f21efca67dffffffffffc35e0bd5cdcf2a0a00500afff8c37868040082e3e3cf61a01502a
  | 2, 7 => 0x7f00f87ffca1ffc18d8e218cca664c8808004797fabf540000001e500000006363887b739b936202001000f287d0efcfcf77d7febfd6bbe0015fd000000
  | 2, 8 => 0xfffffff86835e0bddfdffee1a01502afffffff86bfffffc001ffe00001502a00073c8003fbff7ffffffffff01502afff80ffffc0000bc000000000feafd0
  | 2, 9 => 0xcf0f0c6003ca1f43ffe001fff00000030f0f3986bfffffc18d8e21edfae7dca80ef05003ffa003e03fcfe00fff82a07f00f87fc001ffc1cd8f200a00400a
  | 2, 10 => 0x7363c8020010022a3230d4100107f0ff0ffc7803ffe003203c0180000000006373c87b7fbff7c1fdffe1ff01502a06363887b7fbbf77fffffffff01502f
  | 2, 11 => 0xf80f3078000140015cdcf2bef0c780faefefbd0600500a0001ffe000fffffffff8007ffc0000163838211e5feafd5f808f07800054003e03fc1e00fff800
  | 2, 12 => 0xf8c8c37843ce1fc3e03fc3e00fff80af8f80078680000015cdcf2bef00500ff808007800000000000000000feafd530f00018680000033cfcf3808004008
  | 2, 13 => 0xf808007803faa0015cc000bef000000fff8007ffc30a017e03ff3e00ffffdff80ff3f803ffe0a91c1c309e50c2805f8c9c37848d66088000000000f287d0
  | 2, 14 => 0xf9c9c7784804408be03fc1e00f3d0000007ff8003ffffe8001cf2000feffdffe38007fb4000002a3230d410f387f5fe3ff8ffb7ffff740018c0000fee800
  | 2, 15 => 0x7363c87b729993418d8e218cca664cffcfff7fd7ffffd6a02301400f387d0aefefbd7f7ffbff4000000000f287d057373cafbc31e02818d8e218cfeefdc
  | 3, 0 => 0x6363887b7fbbf7418d8e218cfeee4ccf080060000000033c20019e5feafd507f00f87fc001fffe02001e00f287d0063638863339b936a02301400f387d0
  | 3, 1 => 0xfffffc7ffc05400018d8e218cfeefdd57373cafbc31e03fffff3dfff010020b8f800586800000018d8e21edfeefddfffff37ffc0540815cdcf2bef00500a
  | 3, 2 => 0x6363887b7299f7418d8e21edce6e4dfffffffffc055ffc1fc03e01a00002a06300007b7ca1f4018d8e21edfeefddefcfcf7043ce1fc2202001000000000
  | 3, 3 => 0xf8cff37843ffffc3203c01800feafd0a808c05797febf573ffc3f9fffeafff07000c0794001f5418dcf21edce7e4fcf0f3ce797fbff7fffe00ffff00002a
  | 3, 4 => 0xf80f3cf80031e03f3c3c31800000000fff80c7ffc00000018d8e218cca67ddfff80c7ffc000016a3230d410ffaff506363887b739bf7418d8e21edca664d
  | 3, 5 => 0x7f00007fc001f43e03c01e000c280007f00f87fc001fe8001ffc000fffff5fff803fffc0000a81fc00c1ff000020f80f007803faa003e023cfe0001502a
  | 3, 6 => 0x7f00c87fc00003c0000000000007d50007ff8003cf5febffe003fff00000a0000000003fabf5418dcf218cfeffdf0007ff8003ffffffe03fc1e00fff800
  | 3, 7 => 0x6363887b7299f77e03fc1e00ffffd5a808c05003fea0000000001e5feafd50636388633fbbf77bf3c31c10000000fffff37fffffe083e03fc1e00015000
  | 3, 8 => 0xefcf0c7040000003e33fcde10fff820efc8c377d7ce1fc3ffffffe1afffffa0007f00003ffff401fdffe1fffffffffffffffffc0540aba03f01c00ffa800
  | 3, 9 => 0xffcfff7843ffe083ffffcdffffffff0fff8007868000002e3e3cf61a01502affffcf786bce1fc3fffc31e1af287d0f80ff07803ffff433cfc339effeafdf
  | 3, 10 => 0xcf0f0c6003ca0002a33f3d410ffaff5f80ff07f97ffff56e3e3cf61af3d7fa30f0f398680540abffffc1fffffffd5ffcfff7fd7ffffd7ffffffe1afffffa
  | 3, 11 => 0xefcfcf77d7febfd6e3e3cf61af3d02aef0fcc70000400000000001e5f287d0e8cfc37043febfc3fffff1fffffffd507c00f07d4001fd6e3e30d61af387f0
  | 3, 12 => 0xfffffff86bcf5febffff3de1a010020fffffff86bcf5fe95c1cf0be50c7805fffffff8680540abffe001e1af287d0e8cfc37043fea083e33fcdff5fffff5
  | 3, 13 => 0xfffffff8680540abe03fc1fe5fff805fffffff86bffe0abe3230de10010020f8fff3f86bffffebffffffe1afff82aefcfcf77d7ce1fc3ffe3cfe1a01502a
  | 3, 14 => 0xffff0c7ffffabf57fffff1e1a015000fffffffffffffffea32001410f287d0000000000030a017ffffffffff3d7faffcfff7fd7ffffd5401cc0a000c7800
  | 3, 15 => 0xfff8c3786bce1fc3ffffffe1af3d02a00000000000000033c3c319e5feafd5fffffffffffffffc001cf21e5feffdf400700200030a0033c3c31800feafd0
  | 4, 0 => 0x8808004003ca1f43a33f0dc100100200000f380000540aae3e3cf61a01502a0000000797fabf57ffe001e1a00000000f00387fffabffea3230d410010020
  | 4, 1 => 0xcf0f0c6797fabf57fffffffff01502fff0ffc7f97ffe017e03fc1e00015000fff8f3ffffcf5fe80000001e50c2805cf0f0c6000000000000000000000000
  | 4, 2 => 0x30f0f398680540a80000001e5feafd5fffffff8680540a8c3c3ce7ff0157ffc80f006003ca1f4000c00200a00000aefcf0c77d7fabf56a33fff410f3d7fa
  | 4, 3 => 0xf8fff3f8680540abffe30dfffffaff5f80ff07803cf5f405cc0f23ef00500f470000279400000040c0c23effeffdfafc8cf57d7ce1fd4c3dffe61a0d782f
  | 4, 4 => 0x7300c87bc30a03c001c300000c2805b8c8f35843cf5fc3e0ffc3e0afff80a0000000003faa002e023c1600f3d000000000079430a017ffe001ffff287d0
  | 4, 5 => 0xfffffff86835e0bf3f3c3d9f5feaff5fff8f3f8680540abfc3ff1fe5ffffd5f8fff3f86bffe0abbc3f31de5ffafd5b8f8f3dfffffffffe33c01e10feafd0
  | 4, 6 => 0xfffffc786bffe002bfe33f41af387faffffffffffcf5febff3ffde10fffff0ef0fcc7003ce0003e33fcde10f3d7f0f8fff3f8680540a8001cf21e50c780f
  | 4, 7 => 0x79430bf541c003000000000000000000000000001cc0321effeafdf07000c0794000014c3c3ce61a01502afffffff8680540abfc3c31e00000000
  | 4, 8 => 0x794001f57ffffffffffffffffff8007fffca1f43ffffffffffffffafffff3786bffe08003000c0100007f0c80f006797fabf5440dcf220a0c780f
  | 4, 9 => 0xfffff3786805408000000e00000002affffffffffcf5fe840c0c23ef0c780fff0ffc7803ffff433c20019e5feafd5a8c8c357d7ce1fd77cfc31beffeafd5
  | 4, 10 => 0x1030f388280540a91c1c30800000000ffcfff7fd7ffffd7fc3ff1e00f3d7d00000000797fabf5440c0c220a00500afff8007ffc001f540000001e50007d5
  | 4, 11 => 0xc800000003c03c00e01a00002a10f03388680140a8001ffe0000d782ffffffffffffffffc001c300000000000000000797fabf57203c01800fea800
  | 4, 12 => 0x7f00f8068001febffffffe1a01502affffcf7ffffebfd7ffffffe1afffffacf0f0c6797fabf541cc0321ef0007dfefc8c37040040082a3230d5f5f387f0
  | 4, 13 => 0x57370c2fbc30a0173c3c019e5feafd0ffff0c7ffffabf57ffff3dfffffaff5ffffcf7ffffebfd7bf3f3ddf5ffaff5c80f006003faa003fffc31e1afea800
  | 4, 14 => 0xc80f006797fabf57ffe001ffffeafd5ff3ffcf82bffe02bff3ffde10f3d7f0cf0f0c6797fabf57fffffffffffffff0000f380000540a81cc03200a00000a
  | 4, 15 => 0xcf0fcf6797febfd440c0c220a00500acf0f0c6797fabf54c3c3ce7ff0d782ffffff07fffffff43ffe3cffffffffff000030800001402bfffffdffffffff5
  | 5, 0 => 0xfff8c3786bce00833c3c319e5feafd5f8fff3fffffffffffc3ff1fe5ffffd500f00387fc001ffffc3fc1fe5ffffd057373ca82831e02bffffffe1a0157fa
  | 5, 1 => 0xf00380680000ab3c3c319e5f287d00000f38797fffffc001cf200000500afffffff86835e0abfc2301fe5f387d007f00f87fc0000bf3c3cf39e5feffdf
  | 5, 2 => 0x7940000173c2001800f287d0efcfcf7043febfc3ffffffe1a01502af80ff07800054000dfc3fe7ff01502fffff0c7fffca1f42a3230d410010020
  | 5, 3 => 0x2a323cf410f3d7faffcfff7840054082a3e30f41af387faffffcf7fffce1fc3bf3f3dc10ffa820df0f3c6f97fbff57fffc01ffffeafd0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff4207ffd700a033e3e399e0fc0780a00bd0503fce003fd9d9e618fca664fffffff8002801403ffffffff0fc0780f47471fd7d7fe1ffd9d9e618cca664c
  | 0, 1 => 0x5424202d3c31e03e6eaeb92aff07f8ff42ff07d03ffe002af6f7eb4fac7d0f000bdf80028ff5ffd09081f405c0000abdbdfd2c3c01e03d9d9e7fffdffeff
  | 0, 2 => 0xfffffffffff01e03ffffffff0ff87f0f42ff07d7fffe1ff3e3e3861fa3fd7fc45f81e57ff001feaf6f7f4b0f387f00000007ffd7febffffd08000003f87f
  | 0, 3 => 0x5424202d3c3fe1fc2f6f7e0bfa3fffff42ff07d03ffe03eaf40014b0507a8f5424203d7c3fe1ffffffff9e0fc0780cf8f8e0002801403ffd081fff5ffaff
  | 0, 4 => 0x307071e781700a002f403e0bf0007ffabdbdfd2c3ce1e03ffd087fff5c02ff307071987c0fe1fc01414601f03f87fffafae7fc3f01e03d09081ff05c0280
  | 0, 5 => 0xbbfbffdaffcfffffffffff9e0fc0780abdbdfd2c3cfffffd0bfc00bfa002fff424207ffd7febffd0bfc7f40fff87fcf8451e7817febfeaf6f7f0a0f00780
  | 0, 6 => 0xfff4207ffd700a3fd0bfc1940fc0000ffafae7f83f01e0000000000f00780fabdbdfc283c01e02af6f7f4b0f387f0fff4206781700a03d1d1c7f505f8070
  | 0, 7 => 0xf424207d017001feaf6f7f6bff3fffff6767986332ff9ffd9d081ff05c0280f67679863329f93fd9d9e61bfca66ffabdbdfffffffffffd9d9e6bcfce7e4f
  | 0, 8 => 0x5424202d3c31e1ffffd1c7fff5ffafff47ff1fd7fffe1ffd9d9e679fcbfe7ff424206501700003ffffff4b0f00780f42ff07d03ffe1fc2f6f7e00fa3fd7f
  | 0, 9 => 0xcf84006781700a03d0bfc1f40ff8000fff420000000000000000000003f87f000bdf987e8ff5ff3e3e399e0fc0780f424207d7d7fe1fc00000000f03f87f
  | 0, 10 => 0xbdf80028e15c3d9d9e7fffde66ccf67679e7b3799b33fffffe000a00500fff42052c1400a02af6f7e000a005000bd00002fc000a00c1c1c661f038070
  | 0, 11 => 0xcf8f8e6783f01e03fffeb9ffffc0780f42ffffd03fff5c0c081c060003f800fff4207f81700a03fffff9fffffff80ffaffe7f83fffe03103e01940fc0000
  | 0, 12 => 0x7ffd700a03d0bfc1f40fc0000ffffff987e8ff5fcc1c1c6000000000ffafae0002801403ffd081fff5c0280fff4207ffd700a03ffffffffffc0780
  | 0, 13 => 0xfff4207ffd71ea3c0000000bf0002ffcf8f8e6783f01e03d0be81f40fc00008b8b8e6783f01e03ffffffff0fffff0f42ff00002800002af6f7f400f38500
  | 0, 14 => 0x5424207d3d7fe03fffd081ff05c0280f42fffe503f01403ffd081fff5ffafffff4207ffd700a002f403e0bf000780ffffae7ffff01e015090809400c0000
  | 0, 15 => 0x307071fffd7febffd0bfc1f40ff8000fff42077c1700a03d9d9e6000800400fff4207fc1700a03d9d9e7ff0dffef0ffafae7f83f01e03bf7f7fdf0ff87f0
  | 1, 0 => 0xbd00f8280001e002f40380bf000780ffa4207f81700a02802f41400f38000000000003c00003fffffffff0fffff0f42ff07d03ffe003ffd1c7fff5f82f0
  | 1, 1 => 0xabdbdfd2c3cfffffd0bff9f40fffd00f424707d017e0003d9d9e618cca664cabdbdfd2c3c01e03bf5001df05c02808b8b8e4283c01e03ffd9fe18cca674c
  | 1, 2 => 0xabd0007ffd7febffd0bfc1f40fc0000ffffff8002801403fffffffe0ffff80ffaffe0002801403ffffc7ffffffaffdfafae6783f01e03fe9081fff5c0280
  | 1, 3 => 0xf42ff07503fe0003fffffff40fc0500f47ff1fd43ffe1c3d1d081f505c0000ffffffffc3fe1fc3fffffe000a0050009800079cc5662cd509080f5f0ff87f
  | 1, 4 => 0xf42ffffd03fff5c3fffeb8000a00500cf8f8e0002801403d9fffe18cea674c2bd05f92fc0e1fffd09081f405ff800d42fa06503f00003ffffffdf0ff87f0
  | 1, 5 => 0xfffffffffff01e03d0bffff40fffd7ff42ff1fd03ffe1ffd0bfc1f5ffff87ff424207d017fe1feaf6f7fff0fffff0abdbdfd2c3ce1fc000000061f03f87f
  | 1, 6 => 0xf42ff1fd03ffe1fc2f40380bf000780f42ff07d03ffe003d9d9e618fca7e4f0000002d3c31e03ffffffffe0fc0780f42ff07fffffebffd9d9e618cca664c
  | 1, 7 => 0x20505190400e01c3d9d081fff5c0280f42ff07d03ffe003d0bfc1f40ff8000000bd000028fe1fffffffffffff87f0abd00052c1400a03ffffff9e0fc0780
  | 1, 8 => 0xab8b8e5283c01e033e3e39940fc0500f67679d6f36f9bf3d09081f4f5c780ffff4207fc1700a00002e38000a00500f42ffffd03fff401509080b4f0c0000
  | 1, 9 => 0xffffffd2c3ce1fc0002f7e000a38570f42ffffd03fff5c3d9d9e618cca664fabdbdfd283ce1e0040808020f00780f205051987c0fe1ffffffffff0ff87f0
  | 1, 10 => 0xf6767986332ff9ff3e3e39ffffffffffff471fffd700a03fffffffffff87f0abdb8e52c3c01e03d9d9e7fffdffeffffaffe7f83fffe00002f78000a3fd00
  | 1, 11 => 0xefdfdff7c3f01e002f403e0bf0007f0cf84007ffd7febffd9d9e7fecdffecccf8400000000000000014600003f87fffafae7f83f01e00002f7e000a3fd70
  | 1, 12 => 0xbd00002fc000bffd0bfc0940ac0000a05bd1d043ce01c3ffd9fe1acca67ccfff4207ffd700a03d091c1f405ff800fff4207ffd700a0001400601f00007f
  | 1, 13 => 0xdfa4206781700a02af6e394b0f00780f42ff07d03ffe003d9d9e618cca7e4ff42ff07d03ffe03c0000014b05382f0fff42ffffd701e000000019e05c0280
  | 1, 14 => 0xf67ff9ffc3fffbc2af4001fff5c02800000007d017fe003fffffffffff87800bd00f82fc001fc3d0bffff40fffd00fffffffffffffe03d9fffe18cea674c
  | 1, 15 => 0xf42ff07d03f00003d09081fff5c0280f42fae7d03f01403fffffffffff87f0cf8f8e6783f01e03d9d9e618cca664cffffffffffffffff1818219e0dc0680
  | 2, 0 => 0xf67679ff337ff933fe9081fe05c02800bd00182fc000bffd0be81f40fc000000005180000fe1ffd9d9e7dfcdfe6fcf67679af3f39f93eaf6f7f4a0f00780
  | 2, 1 => 0xabd051d2c14e0bc3ffffff9e0fc0780ffffffffc3fffe03d9d9e74b0d386f0f67fff8002801403fffffe000a00500f42ff07d03ffe0033e3e399e0fc0780
  | 2, 2 => 0xf424207d017e0000002f7e000a00500000000000001e03fbf7f7e000a00500f42fa07d03f00003fffffff40fffd00fffff07fffffea02af6f7fdf0ff87f0
  | 2, 3 => 0xf42ffe7d03fff403d09081fe05c0280f426707d037fe003d9d9e79ecde66cc098986290c90640fffd081fff5c7a8fffffae7ffff01e03d0bfc1ff0fffaf0
  | 2, 4 => 0xf67679863f29993fd0bfc1f4ffff80fffffff80028e15c02f403e6bf03ffff30707198400fe1c02e00380af00078fcf8f8e6783f01e033e3f7f9e0fc0780
  | 2, 5 => 0xefdfdfe783f01e033e1001fff5c0280fff679ffff7ffbffffffffff0fc0780205bdf90428ff5feaf6f7f4bff387ffffaffe7f83f01e03ffd081fff5c7a8f
  | 2, 6 => 0xabdbdff7c3fe1fc02f403e00f00050fcf8f8e6783f01e03d9d9e61bfca66ffffffffa502b01401509080000000000ffffff8002801402efc1c76bf53faff
  | 2, 7 => 0xbd00fd2fd4e1fffd9d9e638fca7e4f8b8b8e7ffffffffc0000019e05c0280f67679bf7f3ff9feaf6f7f4b0f387f0efdfdff7c3f01e03ffd081fff5c0280
  | 2, 8 => 0xffffff8002801401d1d1c661f03f87fffffff8002801400002f7e000a00500000b8e000281f43fffffffffffffffffff421fffd700bfc000001ff05ffaf0
  | 2, 9 => 0xcf8f8e4283c01e03ffd081fff5c02ff307071987c0fe1ffd9d9e7fffdfe6fcf42ff07d03ffe003d0bfc7f40fff8000bd00f82fc001e03d9d9e6000800400
  | 2, 10 => 0xfff67f8002001402af6f7e0a0a00780ffaffe7d03fff403103e00000a00000f67679ffff7ffbfc2f6f7e0bfa00780f67679ffff799b33fffffe000a00500
  | 2, 11 => 0xf424207d01700001509080b400c7800ffffff8002801400002f7e000a38570fff4207ffd700a3f3e3e399e0fc0780f424707d01700003d0bfc1f40fff87f
  | 2, 12 => 0xffffffff83f01e03d0bfc1f40fff80ffff4207ffd700a0150908000f00000ff424207d017fe000000000000000000307020187c000003fffffe000a00500
  | 2, 13 => 0xf424207d01700001509080b4f0c0000fff4207ffd71ea3fd0bfc1f40fff87ff42ff1fd7fffe1fd1010009400c0000000980794cd660cc000000000038070
  | 2, 14 => 0x98986184c8664cfd0bfc1400f38000000bdf80028ff5c000000000003f87ff674207ffd700a02af6f7f4b0f387fff67ff9fffffffbffd099c1f40dff800
  | 2, 15 => 0xf676798633299933d9d9e619fca667fffffffffc3ffffc2ae2f794a0f38780fffffffffffffffe8949674b0d386f05424202d3c31e003d9d9e7ffcdffefc
  | 3, 0 => 0xf67679e783701a03d9d9e79ccde664ccf8f8e00028014033e3e399e0fc07800bd00f82c0001fc3d09081ff05f82f0f67679863329f93e802f414b0f382f0
  | 3, 1 => 0xfffffe7ffff01e03d9d9e618cca664c5424202d3c300003ffffffffffc0780bbf0205afd400a03d9d9e6bcfcffe7ffffffffffff01e015090809400c0000
  | 3, 2 => 0xf6767986b3299b33d9d9e69ccce664cffffff8282801e002f403e000000500f67679ffff7e1bc3d9d9e61bfcbfeffefdfdfd2c3ce1fc22e2e38000a00500
  | 3, 3 => 0xffffffe783f01e033e3e399e0fc0780a00bd07fffffebff3f7e3f9e0fc07800b800e0280001e03d9d9e6bcfce7e4fcf8f8e6783f01e03ffd087fff5c0280
  | 3, 4 => 0xf424207d0171e03f3e3e390a0f00780fff42e7ffd701e03d9d9e618cca667ffff4207ffd700a02af6f7f6bff3fffff67679afff39fbffd9d9e618fca664f
  | 3, 5 => 0xbd00e02fc001e03d09081f405c00000bd00f82fc001fc0002f7e000a3fd70fff421fffd7febfc2f403e0bf000780f42fa07d03ffe003d091c7f405ff87f
  | 3, 6 => 0xbd00002fc000a3c00000000000007f000bdf80028e15c3ffd081fff5c028f000000187c0fe1ffd9d9e618ccbfe7f000bdf80028ff403d0bfc1f4ffff80f
  | 3, 7 => 0xf676799eff2ffbffd0bfc1f40fff800a00bd07d03ffe000000000b4f0ff87ff676799e7f2ff9ffbf7e394b0f00780fffffffffffffe03d0bfc1f40fff800
  | 3, 8 => 0xefdf8e0002801403fffffff40fffd00efdfdff7c3fe1fc3ffffff9e0fc0780000bde00028ff4002f6f7e0a0a00780ffffffad3eb01403903f41d40ff8000
  | 3, 9 => 0xfffffffd03fff403ffffffffffffff0ffffae0002801402efeffe000a00500ffffffd2c3ce1fc3fffeb94b0f00780ffaffe7f83fffe033e3e399effc078f
  | 3, 10 => 0xcf8f8e4003c01402af6f7f4b0f387f0f42ff07f83ffea02efefff4b0f387f0307071987c000003ffffc1ffffffafffffffff7c3fe1fc3ffffffdf0ff87f0
  | 3, 11 => 0xefdfdfe783f01e02c1efc761ff3f87fef8fde0002801400000001fff5f82f0efdfdff7c3fe1fc3fffff9fffffff800bd00f82c0001fc2efefff6bff387f0
  | 3, 12 => 0xffffffc283c01e03fffffe000a00500ffffffdaffcffffd509080b400c7800ffffff90428e15c3fffeb90a0f00780efdfdfe503f01403fffffffffffffff
  | 3, 13 => 0xffffff98028ff403d0bfc1f4ffff80ffffffffd7ffff5fffffffff40fc0500ffffffffffffffffffffff940fc0500efdfdff7c3fe1fc3ffd1c661f03f87f
  | 3, 14 => 0xffffae6783f01e03fffff8000a00500fffffffffffe1fc2af40014b05382f0000000000001e03fffffffdf0ff87f0ffffffff83fffe01509080b400c7800
  | 3, 15 => 0xffffffd2c3ce1fc3ffffff400f38500000000083c01e03f3e3e399fffc07ffffffffffc3ffffc0000001fff5ffaff44040025003000033e3e399e0fc0780
  | 4, 0 => 0x8b8b8e52c3ce1fc3bf7f7e000a005000000518000000002efeffe61fa3fd7f00000002fc0febffffd08061f000000005001fffd7febfeaf6f7e410a38570
  | 4, 1 => 0xcf8f8e6fbff1fe3ffffffe00fa0050ff42ff07d03ffe003d0bfc0600a3f800fffffffffffffffc000000f5f0ff87fcf8f8e6503f0140000000000003f87f
  | 4, 2 => 0x30707198000fe000000001fe05ffa80ffffff883e81f43cc1c1c66bf03faffcf8f8e4283c01e0000000000f00000fefdf8e77c3f01e02af6f7f4b0f387f0
  | 4, 3 => 0xf47ff1987e8fe1fffffffffffffffffffaffe4283c01e0040808020f00780f4404002500300000408081fff5ffaffabdbdfd2c3ce1fc0c1c1c661f03f87f
  | 4, 4 => 0x2d3c31e03c000000000000000bbfbffdac3cfffc3d0bfc1f4ffff80f0000006501700002c0afc1600f3f8000000002500300003fffeb9ffffc0780
  | 4, 5 => 0xffffff800281f43f3f7e3f9f0fc07f0fff4718000000003febff99e0fc0780f47ff1fd03ffe003be3f79de0ff8780bbfbfffffffffffffffeb9ff0fc0780
  | 4, 6 => 0xfffffe7d03fff402af6f7f4b0f387f0fffffffffff01e03ffffffff0fffff0ef8fde5003ce1403ffffff4b0f387f0f47ff18002800000000000b4f0c780f
  | 4, 7 => 0x2ffc31ebfc2e0038000000500000000007c0001fc000001fff5ffaff0000000000000000c1c1c6410038070ffffff987e801403febeb9f40fc0500
  | 4, 8 => 0x1afc0febffffffffde0ff8780fff4207ffd7e0bc3ffffffffffffff0fffffffd03fff4002f403e0b00007f0c40f807fffffebfc40808020f00780f
  | 4, 9 => 0xffffff800280140000000600000007fffffffe783f01e00408080b4f0c780fffaffe7f83fffe033e10019e05c0280abdbdfd2ffce1fff7ebeb9beffc0780
  | 4, 10 => 0x102071883c0fe1fd101000000000000ffffffe783f01e03febff94a0f3878000000077c17e0bc040808061f03f87ffff4207ffd700bfc0000000a0000280
  | 4, 11 => 0x3c01400661f03f87f107021887c01e1fc00014600003f87ffffffff7c3f01e00002e38000a005000000007ffd700a033e3e39940fc0500
  | 4, 12 => 0xbd00f82c0001fc3fffffe000a3fd7fffffffe783f01e03fffffffe0ffff80cf8f8e6783fffffc0000000bf0002ffefdfdf8002801402af6f7ffffff87f0
  | 4, 13 => 0x5424202d3c3000033e3e399e0fc0780ffffae7fffffffffffffffdf0ff87f0fffffffffff01e03bf7f7ffffffffffc40f807d03ffe003fffeb9f40fc0500
  | 4, 14 => 0xc40f806783f00a03ffd081fff5c0280f42ff07d03ffe003ffffff4b0f387f0cf8f8e7f83fffe03fffffffffffff80000051987c0fe1fc000000000000000
  | 4, 15 => 0xcf8fdfe783fe1fc0408080000000000cf8f8e7ffff01e00c1c1c6f5f0ff87ffffffe7ffffffe03ffd1c7fff5ffaff000000000001e03fffffffffffffff0
  | 5, 0 => 0xfffffffd03fe14033e3e39df0ff87f0f47ff1ffffffebfffebff9fffffffff00500182fc000bfffebff9fe0ffff805424202d0031e003fffffe0b0a007f0
  | 5, 1 => 0x500180000000033e3e399e0fc0780000051fffd7febfc000000000000000ffffffad02b1f403febff9fe0ff8780005001807c0001ff3e3e399e0fc7f8f
  | 5, 2 => 0x3c00003f3e3e390a0f00780efdfdff7c3fe1fc3fffffe01fa0057fffaffe0002801400c1c1c661f03f87fffffae7ffff01e02af6f7f400f00500
  | 5, 3 => 0x2af6f7f4b0f3ffffffffff8002801402af6f7f4bff387fffffffffffffe1fc3bf7f7fd40ff8500dfafae6f83f1fe03fffeb9ffffc0780
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 62 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 62 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 671 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 671 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 671 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 671 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 1000003 zs)
def CN : Nat → Nat
  | 5 => 147
  | 6 => 2213
  | 7 => 4092
  | 8 => 906
  | 9 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x7948eea0791698a177d74afa76a306187556960b718f8e7d6fb8c1356d0fe0f268e4e4e466db9e206643ab6764c1de0663e7cc035fd14bca5c930bcd5ae98f565aa3b7d75a6b7b4458569963579601fd56a94ae354994e7b53b62fcb536b05ef50b079c24eed7b194a1b14aa48f83080487354c94739e5fc444ef51442b0808141bc177a3f1f6f863b7298743b08a5173afd34243aefe6513a976dc83a62548e372db2cb2e191fba2dc628ae2cd705932c48d1f827f1f194242e39a4235e07a0231a502322119793208699661eb338a41e54edaf1bdd5dfa1a2ee9f81676649a1484bf2012c109fb0bc7aa0c0b8c6a6407a490de05f67ded05119aeb01dfafd3
  | 5, 1 => 0xe1ef159be0395313deb38808de504faad9913cfed82f0b13d5ac768cd3e229e2d302fea6cfd551abce7fad4ecd419aeecb1fd74dcb1c4972cb0fef37c70b8b5bc5856ea6c48e0325c054df6abf5bab99beb7683dbcd06cb9bc29e35cbbe40bddb98b6680b7ef0e7bb64eee9eb487daaab47e0a5aadcb1527abda313cabbbea46a7de4cf3a6f3c438a678bdb5a5a7542ba2e97798a215b2c9a1a9904a9f051cc69df8e2aa9d5c00239b0033599783c71395bb01e895896649950115f292e0a80292677a288e931b728e34e4c98c2fb1558b6e89908a1db8e589b6799c88ca160c88a75783864c3e8685f2bcd78510c7c1845113ca839ac43a7e279b657df34223
  | 5, 2 => 0xfb6d0792fab04e01fa825f73f9130859f5b33208f4ee8ec2f4a8b743f0455356ed8efba4ec7e9eddec7aa17ceb5d4fede82d99fce7b835ace773748de6bee65ce625a67ae3e8b453e3b205e3
  | 6, 0 => 0x8621779085d874a085d02f6085610030841791d083fd6c208162f0e08129b0707ed6cb107e12f6607b677b407b3494c07af25e10775a1ec075e9da60739fda007351f2906e1468506a3543f068bac9706767f990668b59a066270b9065dd4ba065c533f0651d535064646d7062fbf5006122d9905d53bbf05a2728b056e1c6a0523c6fb05045ff304e7603b04c56123048a5692048744dd0414d58103f476ae03f0aa4b038a9b9f0359d121035313c7032feb0903278bf803144d7102f4bef302d4770002d11f4402804d720265eac4021cf20901f94bf201ef68fb01438c5500f9bd0600e8f1250084a58200708d85006f715c0041c184000d02ca00083293
  | 6, 1 => 0xe9527200e2ce24f0e1a86fa0e01b62a0dc0f8820daf79f00dac89130dac4c390d7e3cad0d79e9760d56057c0d54e8870d4de1ea0d11326b0cf47d470cf202f50cee84f70ce130140cb51b660cb191440c8e7d850c54859c0c4940b50c47b0b30c21e0090c1f53730c16e6350bf28dd50bbdfb110bb15e570bab21590ba5a5e40b917b730b7a83a40b2db0bb0b1384960b0d3fb50b0009ac0aed92790ae832ab0ade8d910a7a801e0a6ea08e0a67a57f0a504dce0a4128e40a2ecd8f0a28b5450a2026d309d0740e09a0ecc4095dee74095c05a7095136750946e4820927c23408f5dfea08f0e25908d36fa608cdff5608c5d7d908b6262508a20fdc086ca7e2
  | 6, 2 => 0x1653aacf1649efaf1646dc5b16455fb91634c5b0162649a815fcaf64159e4528159d4209158c790615704772156e74fb155c55f6152e49f2150a53e815003e6814dad42114cb3ff3147b102514613ff81454b401143e4c57142f5050142d7cc51420da99139366e7136a32521324188f1304017912f6189b12e5bd5c12db705e12c08d3e12bdb201121ed02a1200d47811cfbc97119652021182bb90117c2bc91153fa9211397f411132bf0011010d5410d4a323107bb0351075d42f1047507a1045f31810444c0e1015072c0fef8c640fdab06c0f9f78de0f79f3310f6069530f4719060f2fa5670f09951f0ee380010ed3999d0ecbfb960ea8a82b0e97e027
  | 6, 3 => 0x1d10e1c21d02bede1cd572ec1c9ebf061c93d6da1c87ab891c6bafc71c669c781c460d681c3f645e1c121a011c0469a31bf458b91be4b1311bddf0981bc7d42d1bc598b91bc5059f1bc0d1851ba99e451ba3d1fb1b953e4f1b57eb341b41ce0a1b2b655a1b20f9331b0b1f7c1a7f77bf1a75ec981a3940dd1a194eb31a0ec54519a1836e1972e64219575be2192b4009191f936718fe312018e8422318dec30118c66e8318c31148186d3e8c184756ef1831d99617f5100117eedef617e814e11790aeb1178afbb0177f2052175c8f5917488ca6174731ee174075fa1707523517026fb816e14ddd16d2bf0d16ce29ba16c76dc616c22348167cee7916762a37
  | 6, 4 => 0x22e3469522dac13322d04c3222a66428229ea84722878a82227ec12e2261069c2249719b22419a45223ee31421ec2805216fdb462154388f212b3d4c2116cc362107c8d820f804ba20a80c4d2081acc0207f2e0a207db8fe207cb4142069cb45206861012036a9812012fbe61ffb1c861fee226f1fe87f831fd765701fd634561fccbeac1fc6612d1fac8af01fa524281f85962b1f7bdf641f7ade8e1f60b4651f56132a1f257e031eff40ac1ee4596e1ed56a7d1eb98bc01eb43aa11ea989a91e90d13c1e7e9ce71e6e63221e6566201e518df61e4a4a941e3a6c921e39b1d31e196b0a1dd0dc7a1d97e9611d3aaf431d356e891d32f1ec1d31213e1d11c915
  | 6, 5 => 0x2c0687b52bee91ab2bed6d722bc1ae4b2b9ee2e72b1b07d12b14ddda2b0a64fc2acca0122ac434962ab7ed172a8750c02a5579bb2a42f8da2a427ab52a293b4529836c46294934b8293a2df628b0138628895720286b1b9e28650f14284991fb28215c8928160c692809f16027e61d5627e2931727b2774e27ad999d27927f91274fb33726e0095e269192cc265f9c122657644c264d5994261c65ed25f814e725a9e31e257920dc256c9026253f4ce22503c5fa24b9f75924b7741524861e0724778da8246972692458ee64240f061523d3fa8f23b3afe223b3aeee23ad8de123ac1d9023a239f823956cb4236e145f236798cf2351b07e234808ac23317c97
  | 6, 6 => 0x33714513336567c133655cc6336490763360c6d33358a5da333fb7c2330d5266330c4d9e32f2961f32eacbcc32bdcc7b32b1d7f9327839973272d89d326db029324e352e32345cc9322638013213e3a032110c9b320e165b31e43ac631c0f91531bfec5d31801fb6317bcb6831526e4e314cd10930c40aed30b8824c30b7c7cd30aa67003097cab9309353ce3090bffb308ba77b307e4fa830729c6e304f8ca230241a853011d96c300204a02f51794b2f3656742f11ae742ee3b1f32ed3f8cc2e98b8a22e909ae92e5f46852df9e9c92dd717a42dab7cc62daa2e922d7eb71e2d0230592cf2f1032ce572102ce1d5282cdb0e4f2c8507422c56d5092c541458
  | 6, 7 => 0x3b3938c83b07b65b3ae544c73aa994213aa6e8733aa6156a3aa19f833aa14fda3a17a4bc3a0c3f1639e74c7c39bc61df39b3dc7d39b02910398b25d73953832a39170d9838ebc4c138d7580938b776383899e481386fbac7386bb248384d0d533812b3c837c5859637c3509037b8c209375b4aaf36d132c936c8371f36bbdb9736a27458367c6410366bc811366a38993649e78c361d0b2f36164dd3360aaf183607f61135ff9d0b35fb931135d0a87435c8231235b0ea7535b0c122358d55eb3586c49335213698351f580434ff752034fda04d34bdb520347e407a342ae9a8342460353413ca8d33e9be2f33db914f33cb303e33bc0fa6339c1da83375022b
  | 6, 8 => 0x42deb02342b30d3642a81f32427d86ef426bbb49422a0afd421643fc420c00d141f39d3641f246b041e3804641afc3b7418e4e7f41789e02416cd293415b37c040cf553a409b4086406a781a4068dc44405b314c4035e039401da1eb401cc7b4400a2ad63fa4a8873f880f533f6227b63f3de7c73eef5c3c3ebd2ec13e8919353e8712893e8335183e62048a3e421a773e3054a93e04526f3e0336153df7c6db3d3c77a23d3922ff3cf657763cec1fbc3ce143ec3ce0a8973cd0dfa13cb2294b3ca91f6d3c9cca3f3c94fb3f3c83cb753c6a23833c4f23c03c4ea10a3c3e0ee43c3921173c38f7c43c1b51953bed9dcb3bdce1443b6e59e93b4df0a63b39f2a5
  | 6, 9 => 0x4bed05674be7f0654bdc415a4bbaaf0a4b8e10ed4b8aef304b839dd04b74d78b4b7069cc4b595dbb4b531c0b4b44a79f4b267ed34b1351964b022dce4ab82d294aacea654a7b34264a6a0cd34a45e7c54a431b234a1f87694a12e8fb49df0cb44980f6d7497b506c495154e14939a12e49278d2e48ae002448a84c63487a97c94876857d4837ab704724211546f838f146e5960246851a12461bb65145fc29bb45f98cb645e2e31d45b1512045ad2245459337ec4569b633456561e544f5d96d44e8e68344dbae6e44954f8e447c49af4465ade4445dd3cf44311d034384fab1436727aa4344a82e4337d490432ff0534306915e42fafa6342f4c7d142f04eee
  | 6, 10 => 0x533d852b533404b5530e9d0b52d97ce85299f7515291641a5285dbc4527d33ed5233fede522d2ff7522686ed5216f82b520d4d1351b5c7cb51625035515532fd51506be4514814c7514104b451291c69511ca64f50ec13f350dd8f4750cd324c50b4024a50b24eae50ad59b850acfce7502baee05028063a501fa0494fc303c14fc208da4fbc60ec4f8e91f74f4dfeb54f3ed5764f3e7e714ede9c914ed9a7514eb459ab4eab449a4e8761b24e79f4614e6c68194e6b3a644e48710b4e396bcc4dd22b804d9425824d81df5e4d619fe24d30ef004d26310c4d21e8894d06d8db4cd869a94cc8e1114cc2268d4c84f53c4c7d8b924c51067e4c3edca94c356f51
  | 6, 11 => 0x5b5e3a625b545c435b53b2b55b2d53375b24b39e5b110e085b0a384d5af98c3a5ad1c6605a2e90175a1d2fc359f876b659f628a459d6b3455977a61e5946214b58e4420758b5f743589eb2ff589c02c8587b2a7d5810b146580622bf57fd9b5b57a69d77574f115f573975265738fa335715f6db5706642256f2dc9f56e60cf556e5cfcc56e38f6756e250ec566fd9cf56291a59561b7eeb55fe4b2b55e342da55d83a3b55d30aa755919bd4556cb8ba5562347f550f416a54f4389a54d2d53654d1288354c699fc54a0c42d549abddd548bdb5d5489ee78546c9e57544c88af54123e495411e1f053c9b38a53c9a3fa53bae40c53a5f82353a36354536e1689
  | 6, 12 => 0x6289bb8862622ce36250af68624cce3d62479124623765a36215ea6461fde9e161c7254461b8cded615a1b6d614fd95e612f7650612f30d06126ab6e60f898fe60f6e9ae60f1878b60d1a4a760ceb41360cdc8f660b827fe60a37819609c9784603c7de95ff161aa5fec34b75fe41af05fa05b345f8cc7f05f86830f5f2aac495ecbfef75eaf5ab05ea810e95e776c215e5e121b5e58830e5e523e2d5e3f4c145dcdcf355d94bc2c5d79d71b5d7544ff5d726bfc5d641ff35d5c908f5d23b9665d1b53365cf4d19b5ce5eb3c5ccf535d5cce15d55cbb59bd5cb7beae5ca793295c2c8ca65c28693b5bead9985be35e1f5bd7e1005b8534ba5b75a6755b667e84
  | 6, 13 => 0x6ac0b0126a9c70236a911d716a631ddf6a5f57726a4cbff26a26d70569e7b85569d3f05e6979c4286973129b6972f23869564f37693c88d269167c3868f8b48168b545ea68a6c01f685a247f68453ce0683df9b3683b2fb568155820680d5a9067e0375f67c5a57f67a70eec6789a4636779d9f16743ce77673990dd67079a1666c370ab6657a43866565f546648fff1663c68d36632141965fbfeea65f8fbfb65f3910265b2c29b655ee1656545d2f065458363652035f6651c1ce6651287166499a4c16493c34a6477bd7863fbde4263e5217f63be3a3363a7a86a638af19063451a11631faee462f42ad162f27b0f62f1edde62ebf16262c8f7b76293ca54
  | 6, 14 => 0x71aa6498718f490c717eb04b713d0a8870faba6e70f9dd7b70f3c5c870efce5b70d2473d70ce3b3870c970a870c668e670c2d87570b2ac8a709c253e7088c2127047bd56700e81a96fe3bd7e6fc8c0446facaa7d6f9be3ad6f9a3c8d6f8462d66f64a3b96f3bfb836f3aa5b96f1c1f786f1066c46f0001996ef8bb196eefe9386eee9cbd6eadf3be6ea8d27b6e9ed0526e7280316e65f7ab6e29a7706e1dbeb26e1290706e081c8f6dfa72a06dec299c6d7009c46d18c1b86d0868de6d0235a36cf6de4a6ce681e66ce5b95f6cb855586c5246e36c30edeb6bef18a06bb5c5966b4546206b3a82126b24ad596af631d36ae697af6ae4c6a86ac894dc6ac33309
  | 6, 15 => 0x78e0556b78c30c067859a702784d3de97826d13b7819d4f577f9109777cf7a0e77cd9bff77caa2d577bc8c2077aabff17772ce43775671da7754048d76b891ba76b1a4677686d06f7678536f767434b1766f8c897667618076373a0a760e4cb675c3526e75bf4ab775bb3ffc75900f90757799847560563d752035ec7512dd3b750f3d0474c749bc74c6906a74b1ae0b748c3f407472daaa74703bc47464697b744f77b07416de5e73dee96a73cf2d01736190f0735d9cc8732d7dfb731c63e8731b32ce72ea6c2a72e7a67c72b2f52d72ad26837283ecce7273bd8c72591f1d72514612724a1fd472498871721e152e71faf42571d5cfb471d3914c71cb0ac6
  | 6, 16 => 0x80a9a78a8067d505802d0a5480073f967ffa0b8a7feb396a7feaa8737fbfc0ea7f7c2ed77f706a4c7f3d77f07f3479cf7f1e582a7f04c4dc7f04807f7ecebd157ec7f0777ebd26397ea1542e7e907c707e8b31077e59dc527e58a4927e42f3857e3805447e0365977deec8c87de483997d8f8b627d8d06c87d87d7bb7d75a8a47d711a1c7d5611cb7d28cfc27ce16a4a7c9a9fe37c4f383a7c333ec17c2bbaa87c020ad07bfcbd697b9b9c807b50d8c27b4c84747af4d88a7ad0a7a67ab399517a8e98357a4fa5b37a4a1f037a3191597a2fcad47a0f4fdf79f8ca2e79e3e60479b4c45179954911797db27d797723eb794d6d1f791712e278f2adde78e2b5c3
  | 6, 17 => 0x87c7860e87ba10f68797f4238751d234874bd08e872b1b538720d8a087103ef886fa6aed86de86e286d2591786c8fd9f86bcd8c886b454db86adb4ad869b24d986804027865d7e20861554758609c5c785c7b807858f4cbc85737f8e853f12f5853d4e478504ead584fc0bbb84cf898984c0c9e0849560f58491cf818486e4f0847caaeb842f939a83fd80c483fd3b5b83d5be7383bc793783b94e0f83b22f75833afa4683387cca8332e8e5830077f782c6745982b5df42829e04168297828f828e1f0e824f2cee82449551823032f582278a1b822371ec822329f581d427f681b93edb81ab23ea8191fec581804cda8175337c8163f6de814af4c2812156af
  | 6, 18 => 0x8e018fb38ddc132b8daf37c48da7052b8d8629958d7573368cd74a6a8cc670218ca209cf8c67218e8c660fa48c4fcee48c3604718c2e13f88c02a17a8bac46968bab1b348b529dec8b49570e8b351ef18b0ef38b8b084f088afdc0818ae50b6b8ab7e9028aa9edff8aa3e9f78a964e898a8f912d8a7a4f2f8a60d3d08a5e8c9d8a41666c8a407ae78a0d35978a0699458a00da0f89fd714489f57f3289f44e1889dde66e89b94aea89b0c6898990bd53898a85e3897b7f6a895dfdab8946be898936f87a8917c56488f5e8ed88f5bf9a88ee463388c2a84f88a7de0b887d30c1886864568864567c884473988816470a87f46fa287f18ee387ee0e7687deab1b
  | 6, 19 => 0x93944f5793689f96934a0b539346ce9593289487930275c5930055e392f9d27f92ce5f3c92cd0dcb92b1632c92a7262e92a0ea2c928eb5b89279056f92704ad79257e6b1922008679213af35920f8bca91e9a42d91c97e8291a403ba9176b91c916fa139916c00129169985891622ba0915a87469148348d91473e31912262c79107069f90ea5b4a90e2310990c7e46490badabd90af57c390a376ff908996c790045969900004588fe79d438fe1c8b78fddedb48fc34fdc8fc34ed88fc1a02f8f8507eb8f719c688f60500d8f411d858f329c438f1a93348f1555368ede53fb8ea451be8ea2ce0c8e8fd4b88e8d4c048e7e37408e72adc88e66089a8e2d1fd7
  | 6, 20 => 0x9bb36c3a9b9ce0259b99e52a9b7ca9e89b769b759b36d2699afdf93c9adb6cee9ad43f279aaa52e69aa4b1f79a7ae5d99a78b70c9a4791f79a2a947a9a26659f99f3b472999b05949990f8f69953c0ab98c6060f98c1754298be194898aa605d986ef3b1985b04c698421cff981e8832981afcb5980fd43197e701cb97b093ef97ae47d3975c266f96f6ca4996d36e7c96cad76396999a1d968f8756968335b59680d6d1967908ad966b8a0a965d7749964b867e964098ab95d08ab095855f619581d420957ae12d9573ea7f956f2e7495664a4795369ce29532f79c952324b894c7286c94750494945eea8e94241c6a93e8cab393e03efe93b9fda593b72b21
  | 6, 21 => 0xa2ee7c7ea2cf2a96a2b4fb13a292fd2da277a927a2709683a24e5a47a22b26f3a227a994a21f8339a20d68dca1fb22b8a1e16a52a1dca289a1d7fd97a1d6dbcba1aecf0fa1a9904aa1a0dbe3a180e1d6a17c558fa165c97aa12d8ecba127d3afa126412aa10ce271a0d9f559a04de0309ff78c9d9fcf04379fcedae49fc8d55c9fb7fa379fb3a4539f5f39c29f56af319f519e3c9f3d71c69f298d759f22d2899ec941a89e8de2ae9e58500e9df3b1f69dec442c9dc0329e9d914bd69d64e1e79d3219a89d27437e9d070a0f9ceebca59c7712b99c613a619c5865d79c4a4fe59c2692449c1c65249bf6b7eb9be5a99b9be34acc9be321799bbff27d9bbb83f5
  | 6, 22 => 0xaa18ce93a9f43016a9ca83bfa9bcedc3a9b9410ca9a0c3f1a98528b5a9582819a94c1890a90fbd40a9042a8da8d7fed9a8abe7b5a85b8b66a85ae01ba842f6e4a8314263a8238190a817d3aea810c81ca80d4a40a7fe6ceca7adc096a7918727a760932ca75e1207a71fb9cda71b657fa6f4608ba6d12c14a6c3b6fca6b6a448a6a58c3da69e9546a69240c4a64e60eaa63f0542a6217d8aa614231fa60bb78da5f92247a5d13458a5c2d19da5815f1ca56b8565a55bf6a3a557528aa4f11362a4a5cc16a461a4c7a45b8f43a43b4c34a424b170a407d551a3fc6d38a3f25830a3eac1f5a3b7c1cba3a49b88a393b122a361e593a3572c53a311a8bda30e6b71
  | 6, 23 => 0xb02fc370b029a846b021e676b01aacfcb010b092afdfc1deafdb3347afb1759fafac5db5af99fd57af837ba7af0ba6b4aef5efaaaef2be36aef1b274aed7f391aec9d852aeaa9a72aea5acf1aea322b3ae9d5c9bae968e04ae84379dae7fe6b1ae6d39deae4d494eae465b17ae3bcc90ae346078ae14679eae0df3caadeca76aadce9b61adc53700adb4be8ead91e280ad6bfae3ad6afaa6ad3b271cad2a72e4ad17f659ad080aebace64e7face319baacc3341bacbca496ac8b1fc3ac27ade5abb55782aba2628bab8f3a35ab6c1ff9ab5f1326ab505b39ab09da1aaafdac0eaaecff91aaa25db3aa84a3daaa7361cfaa6a0150aa5c8634aa369a3faa2524c2
  | 6, 24 => 0xb681bf95b66eef51b667a454b64ef794b6377987b6290ff7b6221434b608765bb5d8d78bb5c0fc91b5adbfe5b59feec8b58e712eb57e8be6b55adff5b54ee21cb54645a1b5316b58b527a96ab5249a7fb519d41cb4d51713b4c38c2fb4ae7edab4a70d75b4994de8b494a817b461d67db45d5e4ab45c0edfb4362d16b4267c93b3e8d41fb3d8de95b3a2151bb3a14bd5b38bb292b3766f5cb3454251b31754c7b301485fb2e94233b2e239d6b2d1c668b2cb8187b2b05a90b28bfab6b281c272b255c532b22acddbb212dd37b20dff86b1dec883b1d891dbb1b0f06bb1a71dd1b18c5646b1787c82b1684e23b0f4b62eb07cda6eb072e143b068b7deb0641cf2
  | 6, 25 => 0xbf583147bf15b37dbef0eef8bec6034cbebdbb59be8abe1fbe888e53be2b9627be05ae8abdc5cdaabd8fbf92bd8fa4abbd3ed190bd2d9389bd04998dbcf5189abce5ba5dbccebdc2bcae9b17bca5c68dbc95f3a9bc6bd010bc44a0afbc3511edbc0b8ebabc026cdbbb9bc3d2bb82f82bbb756a3cbb2ad313bb1bdeadbb12da46bb0aa3f7baec0d64bacb737ababed869baaf7b29ba9a29b4ba5df3b7ba36e4bfba086f23b9ebd460b9997950b96c1877b9663dcab9497f0db912e81bb8b11220b894d48cb860ddfdb860a76cb85e64d9b8560d63b8495882b7ff6527b7dfdbaab7b00a67b7183819b6e46b59b6b73af2b6ae7049b6a50b89b6947f3ab686c652
  | 6, 26 => 0xc6c46d2dc6c13e30c6af06f3c66ed437c64cd4a6c64b4487c6470bb8c5fd2944c5f7f3a5c5d0390bc5cebfd2c5c8eb46c5b04b6fc5ae568fc5a8d835c5a1ade1c5856ea6c56911b5c54a3b7dc54153cac53c1bcfc52befe4c5284014c5025877c501b5c3c449cdeec4431bacc43edbf3c4144266c41339b0c3f8aaefc3e935b1c3d67ebbc3ad83a1c39cc798c395bfe0c38159f2c324307dc32215d5c31b5208c30dcf63c2e0d838c2df3b05c2620214c22ed9fac2292d8bc2201a2fc1fc2fc5c1936925c17b78fdc17529dcc166af9bc11c4180c0d27f63c0cda902c0c90f99c0bc7a3bc07d7118c073d3bfc02888fbc0159a5abfc8e5a5bfaa0675bf835a63
  | 6, 27 => 0xcdb1d433cd94a42bcd90563ccd6bf138cd1094d1cd06865dccddecd8ccb6c30ecc76a9e5cc0c4215cbf8275fcbd3febfcbcd6808cbba2428cb9d0112cb7c96e6cb6f3c29cb129a77caf3f0c7caeaf3bfcab17ee3ca80009eca638992ca388e11ca384ad7ca27ca04ca09d57cc9f5b0cbc9ec22c6c9cbe34ac9c12938c9bbf276c9b6e24bc99e4db0c9997946c9907474c94acc88c942ad11c9408d16c9255f8fc9219e00c8efd432c8de6cacc89fb2b9c8979502c864183cc857dbb3c84e3109c83bd644c7e07281c7c62104c7b0a111c7947628c774e0b8c7738b0fc75c19c5c741d328c741a9d5c7098556c6f988cec6e39db9c6dfec58c6d523d1c6d4503b
  | 6, 28 => 0xd794b567d78c4229d717ee62d70e87b9d7076268d7009b8fd6f900acd66d630dd64d6b50d633b72fd615f1a4d5e503f9d5def0f9d5ca3bc8d548bdf2d5261d26d48082f0d474a303d4670795d4580919d4390444d3eea602d3d61dd2d3a6c3edd364b57dd34c9454d30e660dd2fa1403d29e1aecd28ca4a5d27ca90bd2152ca4d2064a22d1dbf86dd1cf5525d1c33537d1bec782d1ace946d18005e6d1502628d12fbcb4d0f34cccd0ef2ff8d0e18a6dd0caf70ad08d2951d088e998d07b4e2ad02915e7d017afc3d00d882ecfcb6797cf9e481dcf95c2bbcf79184ccf765430cea90e2ece9182ecce6d6083ce579dfcce2db2f2ce2adccece021f44cdbe660f
  | 6, 29 => 0xde2a09e3ddf99543ddda7345ddacf4a7dda0cd1add98e4e4dd46a903dd2ae42ddd28f560dd1a5130dd0a8e2adcfae35adce976efdce1ca8ddcd92af4dcd5bbcbdca6b83fdc863db6dc3344abdbdb62cadb989612db548db9db4b9c71db4ac1d2db405a45db330ceedb17f73ddb0a6678daf31bd3daec54fadadcf29bdad5f514dabc8ec1daa0d455da98b95dda43ea2fda359ae1da1f7548da17578fd9eef7e0d9c53e9fd9b8564fd9a9c30cd955c0f7d94a3e65d92bce36d927e38bd923bf5cd919ecc2d907bc9ed8f8b7bad8ddec04d8b64d25d8ae0822d8a86efad89bda07d87e8fabd8767eb5d86891ced8018b27d7f48b6bd7e24547d7da5f6dd7c56684
  | 6, 30 => 0xe579ef20e56a9e36e53e1694e5341e17e526b3d0e51cba59e4f2c943e4b1a081e4847f2ae44c0517e4272f81e3a7e0dee3930a28e378b7e9e36bbea0e34ebc79e32590f8e30e92c3e3084e54e2e52d6be2df4bf4e2b4278fe2a263e4e2977b0ae2861bfde270ac44e26719dce257ef6fe230aa29e220d536e212d60be20cf8a5e1e95036e1da5fcae1d59ac2e1c224e5e1765cc4e1534288e11b4d29e10c4841e0bea03be0b889c2e0b31164e0898042e08631c6e08460bfe07be4d4e043a8c3dfdbc5a6df800535df4421a8df366620df333b1fdf188af1df03b0a8ded674a4deb9ec63de7a1d69de70f0b4de6d9172de5729c8de47f950de2fa39ade2a1973
  | 6, 31 => 0xed057719ecd525d3ecc52c5eec414f8febe63e72ebbc9cdfeb871157eb58fee7eb4dbe4deb441abdeb4266f4eb276e01eb088ed1eafcfd6deaf565ffead6baa3eac7c14cea4480d9ea33be1bea0fd5dbe9f42487e9ea58a2e9cfc196e9c5d549e9be7bdbe9be0725e992e920e9900dc7e97c4bc5e96efeb6e96bac87e94ffcc7e92a7697e92a072ee9158928e8ee47eee8d48189e8c6d298e8bfdfa5e8b8e8f7e8ab48bfe898489ce88cfa95e87d141ce81f7908e7f0e029e7e6a2b0e7ca586ce7c0c5bce76bf8a1e761e9fbe72aa686e721b0f1e707f912e66b2a98e62f75f3e61d4714e6090578e5e59aa3e5e21996e5c6e46de5bea04be5b5494fe5ad8aac
  | 6, 32 => 0xf570256bf5602800f4fcd60cf4f3cd87f4f3a39cf4ee8ec2f4cebb2df4b2ea2af4ad25dbf48f9a13f48a339bf48a1354f46ba0f3f463f7d0f44218b6f40ad361f3aed715f37d2702f376e221f34e2f8af3401b9af331641bf32cf319f2f67a48f2d6b7d9f26c52a8f22698dcf20c2838f1ccd6b9f1c33136f1b60de5f1ab5d02f1a02459f173dea1f15b35e8f1508dd0f12ec167f120af6cf0f072d9f0ec1e8bf0849e6bf07e9ff7f0169370f016237ff009d9aeefa638d9ef9d644fef99f23aef95ed17ef809bdfeefe3534eefa0aaaeeb37ab7ee938d1cee6c57bfee56e723ee3a83c2ee20693fee022174edf83327edbb7b01ed86e460ed680530ed1632d4
  | 6, 33 => 0xfc911708fc8e6499fc53eef2fc3abef0fc3a3c16fc34e4f9fc33f735fc2e58c5fc1cfd51fbe771f4fbd9d686fbc97509fb98fd27fb94a8d9fb503444fb49c067fb339537fb2769a1fb21bc0ffb131273fb07fd20fb004acbfaf46d54faab5009faa3107ffa9e963cfa972d19fa7bfc92fa6c2a85fa6a76e4fa6063f7fa0e1e58fa00b107f9fd505af97d2815f96a56bcf96855b4f95b6efdf958e826f9171f37f9093864f8c65d94f8c2c473f8c26b80f8a899d3f875b092f835839ff812c73af7c0802ff77e1e9af7732eb1f747dbccf7416bb0f73e94e8f6fb9431f6c79da1f69a0e3cf699bf0ef647d96cf63bb66ef63651f4f5f5b033f5df0cd4f5ca6caf
  | 6, 34 => 0xfff15e9cffeea472ffe73637ffc99e93ffc3b454ffa3401eff98faefff865f73ff809bd5ff76ef68ff73ed6cff6e17b6ff54f8d9ff383575ff2a1ffafefde734fecd7826fe9559b1fe8abd53fe52c840fe4671edfe43c719fe394ce5fe16e45efe0b4994fda7157bfd9409b9fd8a2284fd7b98b7fd4e02aefd252b0ffd067374fcecfcdffcafd90ffcab6904fca42d3cfc980b89
  | 7, 0 => 0x3acf4e803a90ba403a44c36038c83d9038b933e038a9b9f0365ee360359d1210359733b034d0a2a034c749f033b016d030734d703046bcb030096a102eeac4f02d3543102cd4b4902926887028d7fe702854e56027ffd780278fe4402725d100269a96602669c5e0263fd8e025cd0870248c4050237e289022ae010021eb2720215e206021110a90206bc8b0200d1f901fdbdd001e812a201e2776901e21aa801e0a9df01bcf0b801b3ca2a0197abd4017e3d360172f9ca01511ff901471fc3010d96c10108962d00d9a7b800b8c26200b358a700850ab7007cd496007a367e00725b41003fa85d003b0adb00211112001fb0a00018d2f7001714eb0003cc62
  | 7, 1 => 0x75e155d074723000740d6b307336962072c59780718acba070736da07050d9e06f8164206d7978a06cbc8a006ba441006b192b306984171069670260694ac76068d68cb068ce9a4067cd2b5066bb6e3065381360634a8420628daf206239bf40610549a060a0b9f05f9d31705e1d83b05d1cf8e0586798805847f9b057639c4056def2105623e9d05564022054d1337054420de051de1c10519a7a30514cb0b050a2f1304f44f9804d86f7404c8b8d004c161ea04b80ce504b200d90488d7a504887fe704886bb104851d6304819f120474240b045b01ae04541d5704430eef0434f893042e4c8c0426c44604036025040201b803fa382403e8762003b830ae
  | 7, 2 => 0xbe854ce0bdc68c60bd9664c0bcdfd280bbbbb000babc1630b8a4f190b81b0990b673fd80b6329f90b59cc1b0b550b380b4da98a0b4384fb0b018c320af2a1ff0aed92790ad929ee0acd14a00acbab5d0ab4da9b0aae89de0aa5dd510a9e61f10a7e30000a650bd10a4e2a240a2da7620a24baf109f7e23309f7461509c8a08709ae65c8099f7102098009040972a07309706dbb09646f300961112e0955cb1209491a7309340814092c900109013afc08f576a908ddb12c08aca11c0889a5ba087439520871d3f5086e2ee60857763f084c62b9083fd6c2083b7bbc0839a6e908296f1807fe429307fc4f3307facc8d07f9bbbc07f6459607754aff076883d9
  | 7, 3 => 0xfc69b350fac6d660f9a793f0f8f23080f79a0070f66c8d40f57d5800f53fc140f539d140f468fbf0f3a0f230f331f140f3305970f29a4670f1573e00f0663670ef8f9200eeeffa90ed3999d0ec5d2410ec4e3590eba8bab0eb8ce0b0e8633a80e71adc60e5d59090e4a42ea0e470fc20e40cae10e1aa0e30e1722a90e11d8fe0dd9d0890dbd7f980db71a910d9831140d8ca62f0d89bd030d8348e00d805a200d7e3cad0d7ce4110d67f57f0d5331ea0d50289b0cfb2fe10cef07920cedc5dc0cd76b2b0ccbb34a0cc72c730cb191440caa21390c9eebcb0c985a870c961fdd0c835cb50c811a4b0c6597450c6122900c58614d0c3074040c2ce1d90be8a485
  | 7, 4 => 0x149637b514915601148e6121147a9d64146ba58e145b70d314545dbb14468c931440bb2c14358f3d13f7318b13deb1be13d8c00913c669d713c34c8f13be117b13a4e2e013a3e081139ee73f137d61181357a6a3134e8bc7132913f01320af2c12fc308d12d1c16312c171b512c08d3e12af4c4b12a72040129ee8691280c9e31276fd6e122fb7741218e96511fce26911f7623311bf3bb411a93903117c5d7a1172c20c1157851e114d0c4e1140590b1123093f111a1373110d9edb10fcebd610da3e6210a3a20710a2a7b610919241108b24381089fdd71083eec0108121741059d75a101d4a88101199770fef8c640fe29e060fd2a7a40fd255030fd0113e
  | 7, 5 => 0x18e0908918dcaee318cf3e8818c3339318975c07188ce5741875ffcf187075f5186a79361849b63b184900c6183ff8101824ed1f1818e7901787f8a117780738176ea95a176286c9176185ea175c565e173efb46171943641718af2816e1f1df16e0cdd616d92f2b16cf221216a5bc5f168aa1d416896db3166294c1164bff821631258116216d3f1611a6a1160e1f3c1605caf815f3c0db15caff8e15a2b6ba159f1f52159cf6ac1599555c1593336a1588c85e158277e4158212cd156aa85115690c1f155c55f6154bf885153a23ae15345fa41531166d152d2a2c1516600d15021b7215008eff14fac20614dd65fc14d5748114b1ac0014a8fff314a52f6b
  | 7, 6 => 0x1d1657a91d12343e1d0dc38c1cfbc68b1c94c9621c93e2171c89f7cb1c34b06a1c283ddd1c08ee991be92f8d1be3d1621be34a5d1bbe8b3e1b8f739a1b7da2521b75b16c1b6d93771b4d3f551b48b87e1b42b1e41b3544fa1b18a8cb1b06387c1b0127a91ad9c0981acdab4a1ab3821d1aa66d161a9d6f251a8afcd71a783a8c1a6cfec61a64ae881a61f3671a6027b11a4940cf1a431aa41a3fd7aa1a3f1a7c1a3ee4691a3c18251a3a645d1a2afb7d1a2a190d1a28939e19f4a6f619f498b919ef06f619ea819d19e868cf19c8f67619ac6a8c19788750196505da193d1ac219220a211920aa4e190c0390190add4a18fa334918f035f918ec486a18e928e1
  | 7, 7 => 0x21c21e0021bb6faa21ac1264219a7eaa216d3cff2168fa922164eef321620bdc21428f2e2140ef1621394cb021239fe92123956b20de5b0f20cb153b20bde5fa2099e2f1209228eb208082cd2077995520725b19206dbbff206237a8205d3b1d205b00812042df77201a18041ffed3f71ff09e4b1fe0ae971fd4e8f81fd032151fcf8acd1fca4a371fbfc7921fb152241f94a0111f92d1c81f4ee5121f4869141f098e7f1eb18d201e9e1baa1e9226811e8af98e1e7b2fa21e762a731e5d95341e54845f1e4b19101e145e061e0de3c01de48d001de19bf01de052241dd6eff61dd63b081dbd1c4f1dad5ce21da5711c1d9d65981d9823f71d88c9921d655450
  | 7, 8 => 0x25fa8b7625e930cf25e8663e25ac1bd6259ff6e72599a14b25979d9e257515d42570057a256b42772566ee2925560b9d2550a85e253d2c4125261eb12521def8250f108824e7f77824c5cc6224b30e0f24a05f71248a45722486df6d2469726924645cf7245c077d2459756a24281a8f2424f4992400757423ea8d6223b5361423afa6d423a1a038239a5deb238e2cf5238af795237d9557237ca80a2357ad6e2353d1b5234a854e23432546233c9c0c233009db232d043f23192d782309bf8222ff0a5d22e8ac3722e547c222ce4bc6229ca67f229650be2292c1772256b2b32247f5e22246ca6e222e0da8220f8465220b3d6121fc318c21e50c8a21c93742
  | 7, 9 => 0x2a2ee33b2a1e57882a1a794b2a0bb78c29eb184729c9156c29c225cb299be3e32965411d2959eecc294934b82937a2ed29218d52291e8760290f1143290a7ac528e4761628e13a9228dc24e828d02c8428ba2c7d28b37d2828a2b0bb288dc168285ab5bc2831f24c28262798281f25ba281a77ef28160c69280e680027c2deae27b2301a27b1a6e027b105e627ab18d427a8a4f327a6908427a0ef7f2791d41227888f4b27780acd275c67d4274fb3372712da9126f7705f26d98f7d26d9250026aa1d25269c8d9e269b2fa82699c1fd26929b7d2687e3d126798bc72673da6026635c582658d2ea26451b6f2639988f262e71cf2619c71326123c6f260897bf
  | 7, 10 => 0x2db807f52db02cc62dab4fcb2da777332da0e3fc2d8348ff2d7b937c2d719eca2d6ca2082d65345d2d5b8f112d5a60a52d5181f82d44b1a62d449e7f2d0a40cb2d0230592ce0be122ca50fbe2c9f13472c9e63792c981e982c8390072c797ad32c7270a62c68a91b2c56d5092c3830142c28d4872c1e52ff2c197c892c1711c92c02f2d12bf097842be6f2fc2be151852bda4b0b2bbeda2c2ba11b7d2b8ad0c92b860f7a2b5da4af2b583fd72b4c1d462b43488e2b2d79052b2aacc32affab922afb56f02af2d78d2ad2f0122ad183582ab7ed172aa03e222a900ce12a8b07b22a80367c2a7bfa672a68d3392a617b402a56ead22a469b1c2a4542e92a401a3a
  | 7, 11 => 0x32adf21a32a3b0fb327cabc23277351632345cc931f735c631f1902b31e2ac6731d217f331c2b4aa31b372bd319489aa318c9d67316fffe2313c442c31022c1330e888ae30dd78db30dd4b8230d4175b30c89a0330ae7298309b66803093ee2e309005fd308accb230737dac304b7899304ac34d3047756930241a85301296502fe708432fd0c8bf2fcd65642fc50ef12fb6dc102fb2a5b32fa1974b2f9380ef2f87606c2f8124892f6eea742f4ce4e72f30afdf2f13e79c2f02d4922ef40ace2eea2c722ee7105b2ee471a82ee1ef002ee16e7d2ede90f82eb60a952e93e8dd2e8a52352e5eb9fd2e42d5982e3e02242dfe0b262df494572dd5a4392dc524ba
  | 7, 12 => 0x36625d113637b24a36149b0335ff9d0b35d9275d35c9734a35a5f93c3583b552356ca84a356836a23563c0c3356285573556bd4b352e818b352275a235209b083506694334f7a43434d76d8934d24efc34c35a8a34c2f78c34ba77fb34aa014e34a8d18934a896ad349df0ad34952e68348b185d346b773e346b376c346a2e513463816f3462b20a3453ff053440e5de3432f04a341aa604340b297833fda96533ea8e1933d3f18133cce84833b91ecf33b5ccbe33a7a59933988fc1338bb35b338a1ca7337332143371d4403369bb94335bc49633486260333aafde331641fd330d52663305828b32fa078432cd9bd432c9337332c8ce8c32bb196532b493be
  | 7, 13 => 0x3a2c1caa3a288cc93a00546e39ef66c339e74c7c39db1a3039d2488339cc732239ca8b4939a9d87439a86ace399f533d398d3f37398bb8563985068d398487bb39513101392f979e392223fc39054ae738ef834a38cfba6638b091da38a9875538a7fd9a38a41d74389ae80138919866387b1cbf387afa253867712938676c70386345be3859b83d3856141b3852bb35383b2726381f051837d5595737cb8602379eb14e3799c9ca377e22cb377350a2376d1d163763eca23760fa8537556eea3742564437162981370d483036fade9836faa3d636eeb71936d7a2e736cd95ce36c0e5cb36bda81636bc899e36add9e036979f0f3695c074368b47e136818c29
  | 7, 14 => 0x3e229e4b3e0be63e3e0a7d053dfd70c53dfc3ca43dfb65573df8aa513df6c3483da35ba03da17aa63d88c68e3d6c9b003d682b863d4e525e3d442c253d3c77a23d1667973d10a7fa3d032ceb3ce343e93cdd77423cd646c93cd245dd3ccac8783cbb73d13cb2eb2f3cafcc973cabd8163c93b7053c81919b3c7912313c748b5a3c5e0d4b3c3d6ca63c27a1333c2083c43c1bf11f3c0abe833bf12e2e3bf01a9d3bd2d90b3bb221353b8382913b81437c3b6903c93b56119b3b55015b3b515ebc3b49612c3b2b436d3b07b9423afbed9a3af64bbc3ae65d413adce6ed3ad828633ac6040b3aa8c61c3a9be2e13a8b160f3a666f843a6067233a4df5853a418e60
  | 7, 15 => 0x42e680fd42e3b17442c00e4642bb876f429fefe0429e351d42955698428ab5b9427d426c426bbb49425f2ac44258db19422aa35941f06d7b41e4d91741cbf2d741b9e36641a9cb3f41a8bbb74198f266418fefe44175ff7f4161133941541f5c414f03a04144232b41386e0c4136793c40e5456540bff72d40a2a19d409fdf8e409d8ea5409bfd2a40909ca74080547d406a781a4064ad844061b8be4052a4c74033fcdd40076d2b40070b003feadf753fe6b3ad3fcfe6593fc490b63fb9f92f3fb75f923f2faa393f2119cf3f126c4a3f026bf83edba7753ed9472c3eb82aec3eaa72463e56a7a13e54954e3e498ccc3e4190b83e3e98ce3e2fbf323e22cbef
  | 7, 16 => 0x471883e646fb998146f4c16a46eb1c9846b9641746b7a8a046a13a40469e2a3b4699a364469835b94689ca45468109b64670bf5e466844034664e36d4664bce2465f361f464f44654645cc1f461852b84611a9ae46026c8b45fdc87f45b7ac42459e6aa3457e114b4576167045696de1456046c94553211545502ba9454909f9452ac1f5450af2e844e66b3444e497a544df378844d36cf944ca91d244bcdad944bcd97944b08959448948104481eb894480927d445bffbb4456494644503df44406b10843f2fd0d439e806c439d0f55438d6fbc4373c8be434de121434be0354349062e4348f90a433cf0e0433cd8034329a1324329086e43277ceb42fc4cd1
  | 7, 17 => 0x4acfcc974ac95b1d4abdbce64ab8c9614ab752664aa904ed4aa3620b4a9278764a8d71754a7583b04a73d0f14a73a9434a6fa4fa4a5918424a40014f4a0f75704a0301c849fc9cc249f7e8f749e7015949bac4d349aa6f1e49a72e48497340a64971837a4957db7b493a3d1d492064964910367f491005b948ff590a48f04eba48e9178448e5964248e3816848d1ef0c48d0511048c8761e48c19e3a48b9f3ff48ae5d4748a8944448a3c8c148a124774872ea8a48716d11484ee3d74838e1194837ab70483150dc482cec97480cb1e247e2bd7147a504404794e5b94786c6394770e49f474921c147474923474259be473799a04730283a47302050472134e7
  | 7, 18 => 0x4f6d19024f6bf41c4f3ed5764f31d25e4f24ff0b4f16eada4f13be704f04a3034f036c444ec2b0cd4e6ea55b4e5924bd4e4ddc384e48c8144e4303184e40d6d34e2e8a344e2bbaba4e1cec164e09d86b4df4d91a4de14b654dd2bac44dbd98f64d7b66b04d63f87f4d4b567b4d241f5d4d20a65c4cd14fad4cd0dbe74cc8e2064cc485d94cc3774f4cc094384c72686c4c69ea4d4c6024044c5607624c51067e4c49b7504c46c6294c1848104c087ea34bf461184bd18b054bcc445b4bb9cae44bb49d334ba3a3cf4b9a278a4b8b6cd94b8944854b84193b4b6e49b24b6216f84b5f39c64b5ac0d24b4399284b2eba714b02397e4af064484adf0b444ad91434
  | 7, 19 => 0x5463bde35453ada2543a973054147719541207fa53fc1d2153f5064f53eaf9ec53d736e353a04444538193295376a2805371a5d0534c76df534346325320e06f5318b0d853162f4252f5ff4052d2424552d202bd52ca2a5c52b3077a52ad570952ac65d652a211fc5279c0ac525da074525a5ec6524d40f8524372a8523d60ee5214a1c25212e8a051f16b0a51e1b4e551d0521c51cc5d4451c45fd151b1af67519c60c6519bc83b518d9590517fdeed51769629516419625161fa2b5154b6065150ae8c5148299a513ecbbc5132a92b5110bf15510581825100d81050feeb2550e6fc6a50e5834250bbbf0550806754507b989b4fcc8a974faf92d74f8d46e0
  | 7, 20 => 0x57cdfde557cdd61d57ca1bdb57bd923e57a95cf4579f0127578326f1577d1141577c7683574f1fe0574c9e22573941f75709f23356f3f37a56eb9f4856dc861b56d2439a56d1825156ca85d756c5365356bb8c3c56b41a7856afe04f5692e73f5689351f567fffe5567a155356796a725659df4c56545237563a78db562e68c0560c76735603c3b355fd9ae555f158c155e183b655d0127455bc0b8755b754a455ab9ad6559fbcd8558781a6557be24155727c175538b598553541d55533e305551e62965518053854fe4e1154fa738154f617f054ee18d554ec62f554e8301854dcaa4c54db647454ced13e54b8ebb754ac8dd75492f449548015ae547d0fbc
  | 7, 21 => 0x5b3ee7ed5b3c499f5b24b39e5b1422c45b0b5c275b062cfe5af98a7a5ad3fabf5ad1c6605abe15825aad7ecf5a9af4d95a8d0c0d5a8910ee5a78710d5a7081345a6e01fc5a62b9775a5da5535a4cf7d05a47d5ca5a3c02645a02861a5a012c3959ef7d1e59e7980359e41ebc59d1e81c59a4506f599c8a80597ebef659778eae59721a245962a6fc595e568359499d15593ca644592b44335903bea358ff6c5858e1839158e1661658d5ee0358bed5f158b8e90158a32227589a74695898f078588caf8f587d734d586afdf25862e0395861b97a5850ef3258501a735846ba7a5841c371582390ff580b90255806606257fbd6f457f6a6f457e94cf757e3541b
  | 7, 22 => 0x5f999b2f5f84f7045f7dd6485f73f0a05f5cae945f27f9ea5f22ba605f1a17d95f184d575f135afd5f0adc7f5f05a9ef5ef2ef285ed1ba705ecfe9695ec347775ea6eabc5e8ea4885e7ef6055e71258d5e702ca55e4f78d75e10b2335e0648495e02a1a05df9d9135ddb341e5db47fa65d964a845d7c5d7e5d6016a55d5d06d95d56f4865d53a8fb5d47866a5d3dfeb75d3ce0ab5d3977e05d285faf5cf4c1355ce46f7a5cd8cc225cccc3ef5cc7d1225cbf660b5cbe2ecc5cb421b35c7785ed5c72ff165c52b90e5c5097a85c451ded5bf9eedc5bf87d515bee8e595be418d05bdcfd425bb9375d5bb688295bafff2f5ba44edc5b9583c35b9231ad5b807a34
  | 7, 23 => 0x643018b1642e42c2642661e6641888276413d3b064045c036402300a63f2e36163ed221163e787ef63c5f98563ae01fa6390b82e6375157863723c7a636a6b8e635c3e1b6352e4c26333e1b36325c87a62f733df62b8d1c2628dca6a6287ccdc626ea2df624d3f75624345ff623df798623b32426236ab6b620ca2d76205758e61f6276b61e003fb61b8cded617a25746174733b6148c044613d964f610ddff16106611b60f4928460d219f960d1a4a760b179d260a6253360a37819609360d0607f2364606d431d606198286046f308600f18ae600b98d6600759e55ff458f05fda3b615fc8ba1e5fc85b2d5fbc9cb25fadf6175fa6863e5fa3282a5f99ad71
  | 7, 24 => 0x690ffe06690f97ab6902429d68e1f52468c6c43268c165fd68aff11b6868d2de685b5e85683869d1683754d5682016c46809b71d67de9ccc67d17ef567ca0c2b67b2cb1d67a7d66467a4af0467a06f4b6794da4f678a59bf677f7e4b677064b86729b7d6670c1aaa670b684f66fa0d3d66e20aed66cf620f66c89cc666c78c2566ae8217667d6d6d6677288c667246e6666f0f8f6666fa026665591b665f0a64665d7c056652757e663c6d8f663c68d366227c5d6621781a65d16b5a65be450b65959ae0654398746516361e650860d064ee4d4a64e8477364e3c09c64e0ae6464cb943764bdd36464b6fb1664a46fd064968de2647a04196473e4d36437a15e
  | 7, 25 => 0x6cf0f4b06cd487db6ccdf8616cc2f9956cbec5766cb5f6c46cb4b85d6cb2a7b86c802f496c7ec19e6c785d1b6c548d066c497fa06c2a1b106c1be6776c136f3e6c08661e6c083b386bfe61526bfc17016bb83ea06bb5c5966b970b626b8eb4b36b8a50866b84f6886b53cad96b4bdacd6b4110126b2308676b0e4e9f6b04b31c6b02b10d6aea14116ad136d26acd70e56accf7196ac774876abefd6f6abe90186aa154d66a9bd75f6a8049456a65a8946a5597fc6a504e616a3497026a0f75186a08258969e5369669c814b369c3762f69bf3c5169b24ba369ab27c36994ff18698d5074697b6b3469700cfa6952dbf6692f84ef692e4883692850b6691f4fc2
  | 7, 26 => 0x71021ac770dd42ec70d318f670cc05f970b7db52708426367083057070706f8b705fc2de70534f06704789b2704320017040e15c70356940702a428a7028b0ef7015d47b70130724700faf586ffea0476fe073e56f8b17d96f711b5a6f5e93596f4c773b6f3bfb836f37a7356f21a2976f1066c46efc7ce16ef120e16ee6d7d06ed2d60c6ec3cf446eaa68916ea023076e94eacc6e87b05c6e794ad36e72e3af6e6ddc136e621cb46e42f7886e4239d06e2c289e6e29a7706e17dcc16deae0596de659826dd158ec6dca2e5b6d91f2d16d8b90256d6e077e6d6b16f76d6abd4f6d626c3b6d626b616d52cc0e6d4bb8536d2a7b336d23c3316d18c1b86d0235a3
  | 7, 27 => 0x7560563d755b89d575587f257557495c75471cdb754589b575372954753634f4751a02957516ccc874f28c8b74f0e52b74eaa35274e596e674df7d2274d00bd674cca53c74878da67471dcfa746a3c03746247c67450ef8874441e9e74438d9174390aec7430af5b742bf2db74182d157415fbf573e52e4b73ce9e9073c797e473be73637399ce78737256617370cdfa734145cd733a05b47324db4172f7ca8972f472fc72e4c94672c98be872c45c6a72b9686c72b40ba172a1824a7293e38a72770c427273ef4a7259957e722611b472124439720127aa71fee1f771fa32f271ed7ac771bdbe7b71aa0f0a717f7c15717509e5716fd06a71442e2771061540
  | 7, 28 => 0x79ffbd9879f8e0e979e2a90679daaf7a79cd2db779c09b16799549117947be2979433e6d793fe9aa792d849f791dd5b3790388cc7900648178fe201278e9001678d6e85378d4c91c78cad40378abeca1789cbeaf7899935f7892f1bb78806d2d786ff7e2786f80577859a702784c39b1782d19fe781ab65b7818985b7813a14577d68fcc77d0f0c877d0287b77c5ad5377b4adb877a470d077a24c8977a105f5778014f5777d4b1e77636cd87760b80c771e684776ecd3e276cff60d76cd884f76a1a2cf768e67f0768ae20a765db4197656022b764fc1d576249add760bbd917609127375ece11575db4f3675cbf3ae75bf4ab7759e89ab758cf45a75795029
  | 7, 29 => 0x7dc534f47dc0f8df7d9be94a7d8eb6b57d8c26cf7d75a8a47d6427b27d50b6047d48e7d07d3a74a07d3652297d26eb137d1a24a57ceaf6287ce0e25b7cd3f9167cc1ab0b7cbee91a7ca6b1f67c9d54187c93bb497c927b1c7c922b1b7c9131877c81f2647c7ac5407c741c8f7c668bca7c512cca7c4f793d7c2e6a5e7c037f277bdf92637bbbbc757bafeeb17ba909c97b9ea2947b9e4d777b91e66c7b68b4f37b5dc8dd7b5d56737b401d2d7b215b757b13f3db7affdfd97afbd9547afb61b97afb446b7aeb8efc7acd8dc37a9f779c7a8b7fc97a86479a7a7c59567a7621467a6e9b617a6d1b007a5e29627a4e16487a3067277a2ad24d7a2139297a1a7824
  | 7, 30 => 0x818d515c81706714814ff4758146221d811f7aaf811edcdb811b5ff0811a24fb8115dd00811017e2810a23328107481980ecb8e380e1d98080c5613780a85931808b97488089b01e80768d94806679808058fbdd804a6c0a803af1a57fedc43b7fea0e367fe679027fe1767f7fd609037fcfc9057fbe68c67fbb106e7fb8e4c67fb4c14d7fab33bc7f9ea93e7f8a06e27f892ac07f8842657f844f6f7f7ed7397f546e5e7f44de617f36b05c7f3479cf7f09503b7eea4a887ed02e2c7ebea8457ebe86437ebe417c7ebbd1767ebaa8bd7ea826957ea3ecc27e9f3bb87e8847067e6f5d317e48455f7e343e857e18736b7df879907df590d07de483997dc9be34
  | 7, 31 => 0x856498b38560749a85368ea3851a5edd8518f4ed8514a9da850b341a84ecc10684caf04984c5da8e84a454bf84a336d484a195dd849b2ea08490848c848e5cc08408167e84014cff8400a3c683ef7ca683e064f883dbfba983cea40983c1c26e83bdf8d683ab5cd283a815088386816b835ab1d783579a74834abb408341197e833cddeb833856aa8334d3658329571a8322e2f7831739e38304681d82fd898382ed7c3b82e8645182dd479282d6c66d82d603f382c8abd682b7457e82a652e882a372d38299d2e2829834f482917fef82654400825e11d282598afb8256dd99822de8b88229702081fa021781f22e1e81de77b781dce70d81c81428818ec5bd
  | 7, 32 => 0x88a60ec6889bbbc38893886588824c3d887a56398876ecbf8873800388571e82881cb7288812aa0f881183728806cd1f87eaf9ac87db361187d7267687d0aeb387cf518b87ccdf0187c68f3c87be15d087b6d5dd87ac320f879bccd5877fac1d877233b28762832f875fa47c87125c23870e878b86ed988686eca41186ce1ef986c292c186c16f2986c0a5c286b8308c86b3974686a198ad868db83e868cb118867fae568679d879865befc18649cb3d86484021863d4efb86321e7c8629e003861c81ca861697d9860dcd0485ff435e85fed1f685faae8b85f1c4f685e8313985e7d68b85e2fb9685aa265085a745778591cbce857c8bec8571ef1a8566d477
  | 7, 33 => 0x8bd9b1248bd0db288ba57b648ba56b9d8ba3f0f58b9b32c18b996a948b88b4f38b75944a8b73e7308b6da10a8b60a8f08b5c2ddb8b4d6e548b3d8b9f8b34b8878b2d4e058b2259148ae570a08ae152da8add3a7f8ad7d15b8aa029168aa00e468a9ea4648a98926b8a9666498a85cb618a7d19c78a7c20318a6bf9928a64324b8a5177848a33dd788a0d45cc8a05e44389f01e6889e8126189e77a7c89e33fb089dcd79f89dabeec89d5295489ae013389a09f65898f0da5898d050f897d8e7d895f0d408958c85f894d1fbe894c8511894b2f6889447cf7894242b58934b598890e71c288ffd36788fd51d188de8d8188dbf56488bb8f3588b2315788ad4cdd
  | 7, 34 => 0x8f6f8f168f65823c8f5fa09b8f516bbd8f1a88988f19455c8f0723fd8f06e0518f049ff18ede80218edd89158ed5d4238ed39a1e8ec881098ec044658ebbdce08eb0b0678e8fd4b88e8be2818e68d3328e66d9af8e66089a8e55bc3b8e4ee0e28e4cb7ba8e48dc098e4231008e1de0ba8e175a1e8e1599e68e0aff088e0682918dc741238dafcc178da2c2368d72eb5b8d6947e88d4635528d4619d58d3ad9cd8d35711a8d3535b78d1c25588d0061d08ce099228cd2fb978cc7b7a88cbd36708cb8dd7b8cb46a808c9949928c7d610f8c6722748c660fa48c629f458c6137e28c2378838c09aaf38c0908428bfdf68f8bf7e0df8bf746218bf2716a8bec93fc
  | 7, 35 => 0x92fef7a792f2dd6892de7b0592de06a792db42fe92bf60ff92ba201292b7dc2892a9857a92a70b4192a0e9c99297d91a9279056f92757ffe9274a8b1926d4479924b1aea92467c23923463799225c46e92231d779215f85b920209e891f2180c91ef70be91d5b0e891d56d0291c6c4bb91b0e21c918150889167ca6791679cc39134befa912ff3b69111ecf390ed4f8d90d9df6690b296d390795aaf9074be7a90714580905ab704904e58b0904c5d22903e17e3903c449e901b45419019194d900edd67900ac45e900a9ec68ff4c1ad8fede93f8fedba878fe1daac8fe1cd298fd69fad8fd159578fce443a8fc7e6248fc03a118f8ea10d8f8677948f8507eb
  | 7, 36 => 0x96b8c73696b3be4396a194f3969b6ec696999a1d9692df99968d47c296667e16965e1c719648bab79638e1849631c302962b7f7596230e999621d33296201ce495dbf80595b4af3d95a8b311958bfea49577c3e5956d09f3956ae0969550d29895394ab895369ce2952b79de9516d1ff951540849512f67094f418e794f3e18994f1450994ddf0de94c8772394ae8465949e503e949a142994957859948e0d4b9460b7ed9458481c9440c75294347d0f9429d14e93f1c3f093f0cb6193ea2b7493e4de0693e0fba293d2f30f93b9fda59394e7779379d5f6937711fd935c78ff9350566e934c0978934b506b933e17159339d750932dd5ae9328948793182f78
  | 7, 37 => 0x99fe628f99fba19499f754a599e638b899e0c6f999da05f099cc646f998543e59985132a99843c989976651d99726d0c996c81dd9956a8269952b6ab991d534698fb2ee398ea1f6598ea188198dafee198cf8ca098cb006998c6191498c1754298bdb87898ae6c5998aae84f98923e4e987d5a66987c1feb986ec6fd9866073698617d0198402163983eb6c5982f73d298121399980fd74b9801f9c797e636dd97df6cdd97deb7a597dd49fa97be6eec97a78e0e97a2e48c97a0c0459794f8269788a36c9762cb689761daab975b95ca97424f14973c05909734b18b972b607f97227f9c96e58dc396e37ee496d1624a96cdf98896cb3ab196c33a0096c32980
  | 7, 38 => 0x9d2fe2189d2ee7b29d2829629d1832e59d045f129cffc34b9ce12fcc9cde83579cce58c69ccc7b109cc820cb9cc6b84c9cb9ebcc9cb681f29c86d3249c853a7d9c7ff8909c655b7c9c5af4d49c5121dd9c4686d39c4602dc9c3d06f89c395c149c3813a99c353fbf9c2bdace9c1c65249c16ed849c0fa9ed9c099eec9bf8fff19bf35bbf9bdce6d69bc9c8fc9bc61ad49b93e24f9b8a37a59b88cae69b885f939b7ca9e89b6a8c989b60e1e29b535b3a9b3070669b20fff49b1db5399b197d309af212f69aea02b89ab4e0199ab0e7549aa221529aa0a3eb9a8a4ce89a8728319a7db0719a7833039a6df7309a6cc9c79a6b569b9a3c5ad99a21855f9a1f96d1
  | 7, 39 => 0xa1c86e9ea19fe14fa19e1ee8a18dc68ca17d0541a16bc44ea169b98ea1498f86a13a1999a139d792a12649dda115ad8ea10a17b8a0ff04eea0e9d39ca0e761c0a0e2e2a5a0daab3fa0cd9ab3a0b3da36a0aefadea0a6e5d3a04ace5fa0181363a00984519ffada9e9fe875939fd68b769fc532e79fc16e139fb0e8959f8d854c9f8ab25e9f6254e09f575c759f4c9b4d9f40d0259f0bfd5f9ec917b39e86a88f9e7d46e39e5e84909e561f909e4f2a8d9e4edd599e473d1d9e21bd009e1e77649e15b6669e1471c09e0b503c9dfc50de9dfa2d2a9ded93189de028d19dd62f5a9dcea9209dbad9f29d9f902e9d7c48ea9d70fd509d524c359d4a6a179d323c72
  | 7, 40 => 0xa57062d6a55545f9a5413162a53ec13ba4efdc20a4eaa245a4e8efe2a4dde542a4d7020da4ce1ea4a4ca4386a4b038dea4a9211aa4a3d592a4a2ecf6a49fdba1a49c70b4a4998c22a490fd2aa4862a73a45dc519a455bd8da4552c46a454fea2a443e99da44385a7a4295c5fa4068a3aa3f8b5c7a3f81bbba3f575bea3f17a17a3e26fafa368bb6ba361a76ea3498ecaa342254da33bf427a3351828a330cc03a2fa2faaa2f04224a2d806bfa2d580c4a2c71f92a2c427e7a2c31652a2b4fb13a2aa1c24a28d311ba283e443a27a40c5a25afdc6a25adf5ca23af852a237b8afa22c10aba21f8339a20dfd04a2016fd1a1f9168ba1f89570a1d7fd97a1cba9fe
  | 7, 41 => 0xa9b8be52a9a6cdbba98d55bea96fbdcba95566d5a94774daa9473fb0a9413dbca933498ba91f97ffa90fbd40a901642fa8e50ba1a8e4e9b7a8dd013da8cb3f70a8b5bac7a8aecd3da8ab7ef9a8a10265a88e34aea88e2ee1a885975ca85d37faa8499113a840e5b1a840b80da831ec21a8143bbea8123588a7f992c5a7c51426a7c5039ca7c24a2ea7bc898ca7af02cca7944cd9a76f4f48a7624ec1a735dd33a72ff864a6ea20e5a6d55f93a6c73d4fa6b6a448a693f05ba68c2bfaa6889af0a66ce533a64e3b79a64b5616a63e9d86a6150b95a60ee697a6020892a5fdfff8a5f92247a5e68165a5d5c477a5c2d19da5a19cf3a5a19c53a5a09076a580cb5a
  | 7, 42 => 0xadf27d47adcdf285adbe9f2fadbc9a2eadb81357ada2a3cbad883a83ad6f61abad478492ad45ce84ad239dcead06780ead049abfacc2e315acbb06cbacb7189caca7e96eac9e65c3ac6c8812ac5c9731ac4b413fac464cd9ac427ba6ac294ba4ac248a6bac1c9e3aabfc6a4babf9f178abf6549babf5b9ddabf5b73cabc271c5abb28551ab605dcdab5c8004ab495fe9ab489365ab1e4be3aad34cebaac20fb9aabdf950aabbcdf0aaa25db3aa9d2e4eaa8807e8aa76de3faa6a0150aa650533aa4ef0abaa48d2e4aa45a9d2aa3ca22baa3a1a55aa2ab020aa202d7baa16ef17aa0d36f5aa0b03e5aa00c500a9fbf602a9edbf6ea9e72faba9be6924a9bcedc3
  | 7, 43 => 0xb0e9b2bdb0e8fb43b0dcd3b6b0cbfc68b0cadd84b0c5e3bdb0c2b5deb0c15bf6b0bdfe59b0ac9ee0b0a5e641b0a34d30b0a30355b09b87b1b099bdd8b0733236b072a258b0704e66b067f670b064fe71b04694c6b03cbe0db02fcb83b02fc370b02b0b65b011c267b0077627afebde9aafa50ce3afa2aebaafa2759baf99fd57af8112a2af4e0502af3eed54af341158af176966af0f9397af044f63aefbb29aaef4fda7aef27b0eaeeaab5baedbfcd1aed73025aed0e38eaec28149aec1be13aebf0656aea3142aaea2fa91aea26363ae9881d5ae96df06ae95694eae8949a5ae83e665ae6ecbb2ae4b2b76ae377ba6ae18f937ae15cddaadfc7bb9adfac3d4
  | 7, 44 => 0xb4a5d676b4a5a8d2b49a0e12b48f4924b468b820b46893d9b461d67db44e2f8cb446c4a8b43a675fb4273971b4171871b413abbcb405500eb3dcff26b3d8de95b3d89133b3c23862b3a6205bb3935b33b38c9e57b354b636b35342f9b33c8ad1b32b675db328fcf1b31901a0b3093dcab2f6e630b2f4beb4b2f008ceb2efa9cab2eb81f7b2bbd1eeb2bb1ba5b2ae3ab4b280f671b27addd8b25d0781b254918db2528546b24a6ad2b2384f59b2211ee0b216b8e8b2142571b1eb7658b1eb3974b1c5309bb1c2ff36b1bd8b86b1bccee1b1bb4d05b1b62405b1b0f06bb1af5a9fb1aa589ab198d48cb190c845b1351bf9b12f2593b114c8a6b11060afb0fd60a3
  | 7, 45 => 0xb8c3e395b8c1af7bb8aa1478b8a95c0bb8a4aceeb89e680db8909c90b866e1d6b8625136b85b3496b855b646b845e543b8449cb7b83f217eb8306469b81cdc83b815adccb81092afb802d1dcb7ff6527b7dce3f7b7c59a46b7b75c35b7b1afe0b7a426b8b7a1d600b79db295b786ace5b781ac58b78170c0b77b56a7b749f525b74389c2b7412dd3b722ae07b705c010b6f50fffb6e3e77ab6bcc15ab6b73af2b6b491dfb692093fb68ac315b686afd0b6731478b644571fb63d03b6b63036beb5dba223b5d381a6b5a32078b5a232fdb5881dc2b57e8be6b559be2eb5561afbb50d3979b50ca42ab5076441b4d56c28b4d2c3a6b4b750bbb4b31ec7b4b1471e
  | 7, 46 => 0xbc78e456bc76c8cdbc670426bc59fae5bc47c54ebc46cb72bc431250bc37cfd0bc29645cbc111f2fbc0efd9cbc099a7ebc07de1abc07ce88bbf4ef93bbd44f38bbccb71fbba832eabb9ca03fbb9bc3d2bb92832cbb86b336bb5e4fcabb4eb595bb4598aabb2ccc96bb10a233bb02114abafbcc69baf7c995baf4a817baf15190baeca4e7bad3e395bac8c892bac8bc7cbac47cc3bab56330baa0d00cba9a29b4ba7d12efba6f1ff9ba3b5ba8ba270965ba119a68ba06fac2b9f19f52b9f0e8a0b9eea2e3b9b9e293b9b40e07b9b19940b9997950b99773f6b988c74cb97c6916b977e06cb9698b84b960a3fab91df343b91362d5b8ecd884b8ec79e3b8da9958
  | 7, 47 => 0xc1062c16c0fc5b94c0ea4967c0e0d8f5c0de5671c0dab8d3c0d63e63c0d08e9dc0c9e7e8c0c90f99c0c3924ac0a769d9c099b346c07d355dc0755a5bc061cca6c057897bc04ebaf6c04e6e1ec03dcf5ac0386bbbc0151dc7c0130c9cc0090ca4c007f80dbff7e77bbfdde08abfbd5b93bf9ec203bf91fcd0bf43c4e4bf435fcabf1af8b4bf132b79bf01f58cbed59a59bec37e7bbec317f3beafd096bea38046be68cc5abe5e0f4ebe482e5bbe44956dbe3827b1be080dd6be07a1eabdfbc5f9bdc43e51bdabc16fbd897071bd874c2abd7669f4bd6fc4b7bd3ae4e6bd265f3ebd23664ebd14d8e2bce74427bce21638bcd29b33bc9c1792bc945b81bc819cbd
  | 7, 48 => 0xc470e4adc46d9004c459b73fc446da52c43dd40cc439873dc41c0979c40b0c5fc40970abc4045b33c3fcd9cac3f8aaefc3eda520c3ed9a59c3d4f0e3c3d3b0b0c3b97eadc3aebdd5c39ea9bfc3915422c37f6f8fc3608e1ac3601b2ac3460ae0c334ff6ac328158fc321f200c30a31acc304f894c2ff2446c2ec2709c2d4d0bac2d38203c2ba1e26c2a6e67ec29b8d0fc2906984c281bec1c27ca5adc26ac619c25718f3c25456e4c2377d54c21a432ec1f48217c1ef612cc1ed4205c1e95167c1e82bb4c1e45a51c1e13735c1be494bc1b7e227c1ad2b7ac192edbfc17b78fdc1749118c15b09bfc133ad19c130d326c11705a3c10f5f43c109348ac1065b16
  | 7, 49 => 0xc89d7d9dc894cb0ec85fca76c85ca28dc85bcb40c839b02dc835e3a3c82a955ec826a927c8150a4ec814f69dc7e92c77c7e7166ec7d0b172c7bd935ac7a96fa9c79a7740c795ee00c76fec33c76e83a5c7504573c7362773c728004ec7163040c704a2ffc6f9e5f1c6f988cec6f719adc6f4501dc6eaddb1c6d63d5dc6d3d34fc6bf6a3ec6b92d9ec6af3317c67ecc50c67c3d95c63280e4c5955dcac5874c1bc57e1f2dc5629f78c546c32ac5388e4cc51df79fc508dd55c4fd6990c4f42a4dc4f21481c4ef0d82c4e899c6c4e3cc41c4e0b1ccc4cfb411c4afe53dc4aeac9ac4a5218bc4a385e4c48c946cc481f33dc47bbf15c478e482c477e3a1c476ffdd
  | 7, 50 => 0xcc91dbb5cc72b7dfcc5c5a27cc4b592acc49d0fecc453f00cc278f10cc1f207ccc096c69cbe4a06fcbe1bd27cbdfae2ccbd25794cbcd6808cbc2e72acbb340b7cba6c5cacb91e5cecb83cb03cb706438cb5ee674cb5ba59ecb56eebbcb3e099ecb3cb917cb31410ecb31214ecb1d9a19cb1b8e44cb1526f3cb0f85e7cb0c7141cafdf48ecaf9ac30caf128b5caf033bbcaf006d2cad8cfd7cac5136dca66e53fca5e0c43ca49cb4fca388e11c9f58117c9bbf276c9b9d25cc9a5e978c994a066c986c06fc9723e68c9591932c958b586c945e896c93f43d3c93e78efc8fd0eabc8ec10f6c8e37f5dc8cb91f5c8b2218bc8adab77c8acb613c8a9f2b5c8a64462
  | 7, 51 => 0xd00d9c13d001889acfed3ad6cfd72993cfc4c10acfb4ea6bcfb3b4a2cfb386fecf87321acf7642b2cf6e674acf6a0422cf600de9cf4b55adcf487d9fcf3551bfcf328514cf278b49cf186fd5cf11b43bcf0747afcef074e0cee25172cedbed26cec12c06ceb6af2fcea51317cea2c755ce9a7c83ce96c162ce919f41ce85c703ce7847bace77489fce767132ce5cefd6ce5bec60ce58f253ce579dfcce283e87ce1d0d64ce0d9184ce08937fcdf63819cdda1aa1cda39174cd96410bcd8a071bcd82ee32cd6fd0c5cd675caecd64ff81cd21dbe5cd217d36cd1fadf2cd160209cd135f67ccdb3a1cccc411c1ccb9e8c8cca65d58cca16fe6cc9964e2cc98a1f5
  | 7, 52 => 0xd3cf607ed3ce3b52d3cd6f2fd3c76aebd3b91bcad3af547fd3ab77f8d3a5e260d39c1a95d378c845d374355ad3692975d3490966d342e559d33f98d2d33d0a80d3242667d3238bf8d3233cd3d31e7778d31e5de0d2ffbaf0d2f8f3a7d2ce2938d2c94de7d2af468dd276e770d2684f7ed25af86fd2153c34d2152ca4d208b600d1f52025d1f3036fd1e8eb3ad1e30ff2d1e2f630d1dce080d1b0f51fd1a2f900d1991136d18ecedcd17c8649d14adb21d1146f3ed10558ead104f6a0d10024afd0f8086bd0f2f97dd0f2f841d0e580fdd0e31fefd0e31c17d0e16f9fd0d12547d08aa771d085c1ecd06b9472d052781dd04e647cd02d3d8fd02b021ad029320b
  | 7, 53 => 0xd7808523d750dc1dd7448d64d73e54a5d726f36dd720fa21d7197a57d6fcd054d6f3e193d6ed1380d6ea3ba9d6defc7dd6dac436d6da5928d6d2d9ecd6b2884dd691229fd66a029ed6433e3cd63c924fd631f0eed631d547d61c7b14d61bc4e5d5fed1c1d5ef918dd5c67f50d5c05f52d5a3ff11d59b2a87d5895178d581f24ad580116bd5617f85d55db243d554cdaad545b807d53e6549d5315876d525e02cd4fea7d4d4fae6a4d4ec714fd4c288b6d4a54406d49fc618d474a303d46f5d70d4670795d4661a5cd4636210d4589899d457ff1dd453fd55d449238fd445b550d44242f1d435f714d431b75bd42ecb84d40ecd18d40581fcd3e2fb72d3d41499
  | 7, 54 => 0xdb6ca6f7db58c7c5db578565db4bcb97db405a45db2ff824db1e4a59db1c24eedb15e5c9db139bffdaf31bd3daf2a816daf13087daea236edaae859bda9aa442da88bc5eda834fdfda6b2e4eda62d7bfda6278bbda538603da3f54eada3dc04fda366242da3647e9da2109a5da1d4d21da123d67d9edacc9d9eb3274d9e10c6dd9d0bd64d9b2072ed9a9c30cd9a4bc36d99ac651d9824d73d979e718d95c60dfd955c0f7d92316b6d911d691d90a4d48d90a05a5d8ddec04d8dad6bed8d373d7d8d122f7d8b465cad8a1f484d86fa1ebd8615116d859a852d8411102d81a2197d8018b27d7dced9dd7d58304d7add915d7a50fa5d7a29a74d7a10402d79c2651
  | 7, 55 => 0xdfc6e92fdfa84c85df723418df5de6a5df547611df4421a8df3cdf57df196c70df143752df0a03c4df03b0a8defd97b0dee8202edecf1f06dec423ccdeb91a25deb60c01deb2374ede7ec2d7de6f094ade69b757de5c830ade58cb97de556e8cde4f8b32de4e6caede46668cde2fa39ade2f31b3de2f0a1ede2b016ade0288d2ddfe634cddf8448bddcac9d9ddb0f80adda3ac1bdd886244dd5fb860dd3dc9a8dd2408a8dd1787a1dca40bb8dca2e79bdc9dc6d7dc9a57d7dc8d3d11dc82eb1edc8071b1dc801079dc734e89dc4894e5dc483b19dc18a567dc16c2a3dc0a05f2dbfc2e24dbe044d6dbdd1e5fdb999280db956352db8d9255db8b9f7ddb7fef52
  | 7, 56 => 0xe31b808ce30525dbe2f3d9bce2e7b72be2e52d6be2ac7e6be2a2295ae2a064ade297f00fe28edd40e25f8710e25e5f8de2545274e23dfb74e23c41eee2396ecde2317988e2315853e230aa29e2222272e221c922e22049fce21e5bb5e2080232e1f6afaee1f4a98ee1ee423de1e919b7e1e5382ce1dd772ae1db22dae1d4a77ee16e6864e159561fe158f235e1502ff0e13220d5e12b2adae1212b4be10fa363e10c3f9be0ff0504e0f364f0e0e852d5e0dc448ee0b4a357e0b39e94e0a3d953e0810f14e07fd845e07a342fe0698749e05e2a2fe05e00cee05d32a4e0572030e046cba2e02cd5c8e028e34fe024f61ce016ab79e0159d02dff4779edfe7e78f
  | 7, 57 => 0xe6c7c884e6bcd826e6b50c6ae6b31ef7e6ada6d3e6aa684be698d9d7e68d375ae685fa6ae6858648e66d3794e65a54c5e6480ddee6400815e623051fe6229f87e61776fae616ee12e614229de60b97e3e605f8cbe5ee83f2e5e723c9e5e062f9e5d46adee5c84b06e5bb8b17e5af496fe598e3d4e57696d9e572d4c6e545ad22e5320d9de53101f1e516574fe51135f4e50bc333e4f29e09e4d62f7ae4bda513e4bc7377e4a60a0fe46c23afe4684281e4527866e44d03efe448ec0fe4324e05e41dfd4be4107072e407e467e3fcf069e3b9bcf2e3b1dacbe3ab4613e39f9b71e3915b9ae37de34be36bbea0e353f475e3466139e33c8db1e33987bfe3317532
  | 7, 58 => 0xeaedf78aeadf66b0ead3fa0feac2e4e3eab666dfeab31e45eaab065ceaa5e452eaa24d40ea99603eea95d79aea95387fea8fdc8eea849342ea62a668ea58e57cea0e5c00e9e1f430e9dd950ae9be2e73e9bd36ace9b67bd8e9a74482e982e2f7e973c0e6e9625044e952a6e7e950ffe7e946e980e946a70fe936d034e8e7f8cde8e76009e8e5d486e898489ce89764a0e878fb07e874e010e85a3efce8590283e852f305e843db00e83c4504e816dabde7e2b9b1e7dcf56be7c26592e7c189e7e7b31aaae79e89a1e79d4694e76822dae76204e2e7522da3e750c3efe748e58fe736c268e714a3fce711facfe6ffa0bee6f80fcae6f7833ee6e71e32e6cd54e4
  | 7, 59 => 0xef2c747bef19f734ef0e611fef0d4631ef00f44eeefe3534eef68c10eee5a4e1eedde8f0eecfb5b0eeca0b42eebb5b51eeaf8b10eeae9e4eeea68227ee9d780dee96c37bee907e9aee74e4eeee6a6e1aee5daca2ee20dc72ee1a9423ede984bdedde9266edc62ecaedc1a7f3edbe76d0edbb7b01edb3a456ed680530ed6362bfed457075ed40a00ced3ec7dced3d9c3aed1faf0cecfa1b0cecf45b25ecba5f34ecb76b84ecb18055ec97ac21ec81e83bec65f118ec64e372ec5a1977ec4f88d4ec3f6151ec3d2dbeec2f16f9ec17594debbd6d80ebb08797eba221e2eb83b53deb7701a9eb719c1beb6ef489eb571211eb4dbe4deb3c68e6eb2c4d9eeaf3c6b9
  | 7, 60 => 0xf3f3f956f3c4d8d3f3c27609f3b80d82f39ecd89f39d2667f36bbe96f3354f2ef32bc0e6f31fe4f5f312d266f30a45edf308299af2eabac5f2b72ee2f2aecdcff2827188f27b69edf278679af261849ff2596c2bf234c03af22a4136f220600af21ef25ff209ac01f1fa8d85f1f5925cf1f54038f1e18128f1ca4bd1f1c14343f1a36c1cf1a16cbcf19dffe5f19b1e08f16a2fa6f166bb78f1252749f124d9bbf120a19ef1054cf1f0fda704f0f827f9f0dee76af0b29f6ef08f688ff070d554f06d27daf05dc94ef047f0b2f03b8f6ef02381cff01f19f6f01cf0dbf0117988f0020e40effadb48efcfdd76efca38f5efa3afcdef7e34c8ef3b9b67ef3b5705
  | 7, 61 => 0xf7f92512f7f4d772f7e55ae5f7e18d9bf7de8a9af7d1403bf7cd82cff7cb7ce0f7bb68a7f7b9cfd8f7b3a124f77050aef7629b8cf7601857f758f38ff7515a99f73e3688f72aa682f71cc33ff71105cdf710012bf6ec6316f6eaf944f6eac643f6b57717f6b0fc09f67a16a0f65c7ceaf64ebc17f641b1f8f63f2e22f6302e63f628b4a8f60814caf6060938f5fa7028f5f98e3cf5ef1a9cf5e26ac4f5bf3f3df5b5d4acf5afcc77f59fddd4f59e82f0f584135df5840428f57c9fc2f55c25fff557a31af5385c8cf5324284f51910f9f50efe67f50d0628f4e4dfc7f4d0c6c4f4a3e523f44b5f3ff427e11df41fa9b7f40c33d3f403f5b8f3f86b51f3f7be50
  | 7, 62 => 0xfcf79992fcdc051afcbaf5defcb4572ffc8c3e28fc817548fc64cfc9fc582c3efc4662a7fbff49fafbeabbd1fbe6f336fbdb921bfbd88f72fba19a75fb8eac68fb8d55ebfb6f1fbbfb52b0ddfb45f7fcfb339537fb1e99b3fae48c1ffab88f04fab3b4effaafd971fa986e70fa95cf29fa8aa873fa7d57ecfa5fd0b9fa5f0630fa4d937afa40d9cefa2b1f8ffa22157ef9eb7dc2f9eaf6f1f9cd9968f9bee919f9ba74bcf9872fbbf97b95c0f9473db9f9341b83f9324d2df923c410f91ac2eff8ef553af8d34998f8cbf191f8c3fd19f8ba1f21f8b52778f8a1fb7ef89c8cd8f87b537ef85bb309f83c594cf826e3edf81d1880f81b1bc6f7fff842f7fb39cb
  | 7, 63 => 0xfff731b9ffedf63affb1868aff9e8201ff9c8118ff903fb7ff815d35ff7d1eabff66560fff5805cfff48c573ff3d6dcbff3b5313ff34c234ff306489ff2d0b25ff0cbd69ff08550eff02f2e4feff9804fef86276fed750a1fed187e6fecaa1ecfead63acfea80b5dfea43818fe9f6d7efe9cebe8fe99b856fe8f7e6dfe786220fe5c338bfe52c840fe39c420fe35a760fe33227cfe2f3c96fe1ea45dfe1cbd0efe1344a7fe0fddb2fe0ead08fe0b4994fe08a6aefdec6777fdceaa2ffdcb56e5fdc3575cfdc0830afdb2dd24fd82b236fd76c08dfd706c12fd66e094fd472868fd417e8cfd3b68dcfd39b6fafcfc2069
  | 8, 0 => 0x11e47d9c11855ffa117f85751147ecda10f09dc510e6e94c107fec2310333ffc10124d650fa167560f2c21390ec4e3590eb8ce0b0eaa8def0dda29b70d53246a0d50289b0d2b6d5f0d0bcd0f0ce4034d0cd76b2b0ccbb34a0c6122900bcdc8410b6c7c7b0b1fa5300b0466250ab8c1990a9ff33e0a76f77f0a2ba6ea09c074d0099997f408ebb1c0089e5611082ec85a0820b1fe07c71ef907baa29c079005a1076b9df5076984ea074730140697c630065255c9061ada35055de4cd050e399904eb14c404c5612304b12887043e32af03bd77c4038b837e032db16d02eeac4f02e41be102db0ed302cf878b0254648e022beda20174dfc4016e6ba100aa4bb9
  | 8, 1 => 0x29767f77290d986328f9a02128c867cf288b4b63285c4d582817c88727a0ef7f2792c85a2649f7a9262de707260e095925add76b2592e8422559cd312550a85e2515433d23bbeb80238cba0c2295353b222df8592215779e218dadf720938af6208341592023f5f42013f7481fcf8acd1f2e6b4f1f019f701ebeac0d1e762a731e6170631e151ad01dd63b081d9823f71c8d9c291c4e11bd1c2bb17b1c040c071be5dabe1b7d41671b73b20c1b5222fe1b0674a31a84e4be19d4539019bbc92a18c7225318472a3e176dc61a1735a80f1533ba4b152c7417150ec2aa14e01fcb14b69fc9147d4bac147474a8146ba58e1455233413a53d6b122c844c11e4b934
  | 8, 2 => 0x3cbb73d13cba18c73c93b7053c88bab03c71d06c3c532a943bdcb0373b1014283b0050263adfe42b3a83587a3a74ed063a5366c439d4951e39b97409390c5473388d738837f559d337c9c3fb37c2c53c375eeb7f367e2d8c366fe84f3668652d35d517253597f577359595c535877dcc34871feb347bbf6833e1b7943392d31f334360813247f56c3229bb8f32276d6f320dc10c309e0df03083d80330833624305fae1b2ff5e1442fdc50ef2f8e8f4d2f3483ed2f16662e2ee7105b2e6398882d8a75fe2d3138ba2d0d46bd2c3f529e2c3eced32c3b72f42c0a27d92bfa44df2bf4ef9d2b82c1162b777c1a2b0e83a82a8e0ef62a7b9d122a2e7ee62986f63b
  | 8, 3 => 0x514e06205136fe9350d16f5950cabd5150b2e07b4edc839a4e95a9bd4e9130f54e740afd4e5924bd4e2bbaba4ded082e4dd2bac44dceb5854d9e35834d73fffa4d7209674d5d3ce54d16b6164d0962354cd14fad4c68960e4be1c9b54bce76dc4b7151294b41f4464ab951ba4a2d45d149ea2e4849a72e4849a2776548ec4b33488997e3482904174820d57c47e02910478cc9ec473799a046fa79ff46b295b045bb74dd456958aa4561b8ea453fd8c7446e740b4425aaaf42c1b1d9428efe9d41b5516f41672d16411819464034da1140108e7740036ad13fc10d1b3f72752a3f6f3bfc3f57ed133f54bd343e60a6713dd5d5d53da1af303d9591df3cfb5940
  | 8, 4 => 0x6069e45f6034a2615fdc9bbc5f9bb89a5f3eed9a5ee842765eb04ac75ea9b2d95df04c6d5dd0b3515d1aa7b05d18de3b5ce9d39f5c9b13dc5c52e66b5c1ffd945b600a505aed17a95ab09c6d5aac02b65a8553de5a6b63795a624b4d5a5e76ae5a3d661c5a018edd59ec566d59a30e0f59975441596e2518595888665935cc6458e62cec58e0a96458b6b6f8589c7b3657a7e989579ddafa575d5f3b57558e4f56d86808567d201a5657a5ce562e68c056291a59561ca42055f0984f55cd868b559bd67855360c505533e305552a852755222a25551e629654e57e9754a1f722549d42cf53c79de45362eec652f0ccb052ae6a3851f6229451f16b0a51b77994
  | 8, 5 => 0x706be8b4706a7b097015d47b6f70aff36ef8b9a66eb8b0846eb4dbaa6deae0596d9e86056d1c516d6d1b3e5a6cb5f6c46cb26bb96c4220756bf5ffd26bb0e3bb6b8c28b66b8a0c046b6b37b66b69641c6b3e00636a9de1476a780c2c6a62e1f769bd24c56937f4896901ef89681bd21c681a276d681178956802048267fe6b8d67db7a3667a8b2e9679571d2677bd41a6764cc5166e2ed4a66b9846366a48b2d6561cb0a65602ca664b5df4c64af2ede646e2831646bfa526432ac736413d3b063fad21963bebf1763b0c51663574bdd6346a56262f3cb2a624d3f7561f6d27b615360ba613f626661333fd560fd3b1f60b8149060a9e837609fdb1e607177b6
  | 8, 6 => 0x80524535804c5aa37f7a16fb7f546e5e7f0040ef7ed093617ec85d407e8b31077e4f550c7e0b9a187ded13067dd934ea7dce62717d7ee0797d43eb207ceaf6287ce874927cd795147ca2dc937c854cca7c7eab267c6f50277c2945ad7bec75477bd049db7bc249377bae35bc7b5d56737afb30307ad7c6d27ab941ba7a5ce0897a53ab2779bb3824796e052179606c737907f024790417ae78fcbddf77c71e6a77974a1f775d16b176917042766bfb757644adbc76190b797597748e75970462755b89d5754a03a07500ffc174193d4e73b39f1273b2ed3b73827007727369c77203962c71d28de971a66edb717749907112400670ecac9b70c7e10670855e68
  | 8, 7 => 0x9211a0f592099a2591f21f21913ebca490cc528d8ffdc2928ff4c1ad8f9601818f4d25cb8f398a538ee158488e68d3328e3e17e68e0dc23d8dc528b18d4481ca8cca7e958ca592208c8b35178be0b38a8bc86cbb8b6c703c8b46b88b8b3a584b8afc93f58aa3e9f78a786a838a59bb028a33dd7889f2990089c516a289790a52890063458879300c88485bfb88436add87fc56a687cc1e6387766dfb872939d686a2fee986676df98649cb3d8645446685c9ebd585c0d3a98552bf8485420d498527401084d8724e847d8627846ad76e8466218a83c1c26e8304681d82fd898382d603f38233feca81d80f63816367b681442d79813c9c5980ab684780a85931
  | 8, 8 => 0xa2f8ec46a2d5ce1ca27d0eeaa2272630a1e5e695a1a33618a113b3fda0c242fba0bce93ea0a23b5da06808d4a05d83d2a05bb48e9fdf19a49fd4a8919fad94869f875fc69f0bfbd39f096ea49ed85f909e4877dd9e40400b9e15d2e19e0b503c9d70fd509d2f2cc09d278b3c9d0e3bc09cfd7a789cc6b84c9c96a1ba9c94bc229c8c09a49c32e4659c2bdace9b9bd1129b62afc39b474f359b20fff49ab0d7649a279d929a18b1df9a14dea998c4a86e9885f1549840216398147f20974650c5974577479734b18b9715f80b96953ee5965df89c96463848958a83f09559afdf94fa4fe794d4f65d93e79497933170ce92db3fb992c354ad92b43a749244fcf8
  | 8, 9 => 0xb538d07eb4888f23b41e11fcb409c199b3f56587b3d702d4b351a39eb2e6fa18b2e0b712b2c6616eb2b3fc0eb2ae3ab4b294f320b24c59d3b249320fb1f5493fb1a04c49b1917528b0f4c0c9b02e3511afe01254af6606f1aee6ef2aaebf0656add2e916ad79c6ebad654d41ad2cf727ad1e29afad1063e5acf8079cac898aceac7acadcac656233abfbb570abb0bd07ab757b7bab07e8e5aaa25db3a991ac02a98d55bea96a2274a8db958ba8a2737ca890cb93a881054fa87a6be5a7f78d4da727ad92a7167c76a70cbe18a6a63e66a6a53011a66eabf9a6660099a631ece7a623721aa51f168ea4a6f237a4980c50a45dc519a4166dd1a33fa120a31a4d9a
  | 8, 10 => 0xc5dade93c4d36ed5c4cc9260c4bc4808c4776e72c4573e7ec3c999f5c3ac9e2fc39ea9bfc38b5d92c346d39ec2e4561dc2cd7433c2a1d1f0c26dc188c1d2ca17c17529dcc1730595c14197e7c03061c1bff553e9bf6b07b4bf4a0935beec8e33bee9174fbee785d4beb87532beb30845beb0362ebdee6d33bd9a7622bd50a77dbcead9b8bc951576bc8a2178bc47c54ebc46ee01bbd44f38bbd1b492bb868077bb35860dba59828cba2f7d93ba03cf20ba017761b9e66ee7b96c4a99b941d466b931e5ebb923b10db91cf89eb8ee932ab7d8c7e1b7890a8bb74461d5b72b7cfbb6f5c38eb6a540e7b686afd0b67b7658b5bed94cb59f567bb5462c80b542dd97
  | 8, 11 => 0xd8105caed80db934d7e8132ad7b780c1d7855a6cd731fe7fd6aeffcbd68d4c1bd6516ef4d5ceaf9bd5c899ebd5c7ff2dd584caa1d566e6acd54d1745d4a2c0a5d449238fd406a786d3d30a50d3a0fd88d2b0e20ed2af468dd247a5cbd2453f67d1e411f9d18ecedcd1509890d0ac72aed0a2edf1d0998ab2d088e998d05e714ad04c9cf6cfe750e5cfe46598cfcb6797cf42a826cf0747afcec95c87cdd8cf8acdccf3f0cd62a01fcd152cf2cd0e3977cc9964e2cc9528e9cc20cb57cbec4a2acbde021acb8c978ecb3bfedecb0c1ce2cad21e93ca61fb61ca1d13afc9e8970cc9dccc86c98f21d2c9420fd4c8478375c83842efc7916cc1c752dc9ec67d9e7d
  | 8, 12 => 0xebb69fa1eb8cf794eb4dbe4deb3c7d5aea479fabea102889e9da3d5de9784f08e9317c5ce8f8fe7ee88a3dc0e7d23e51e7cd5c9de6b45b88e68a9263e65f8d3ce6557e46e649d77ce6291259e60a1520e5e062f9e5bf2ef5e58e05efe4a5b683e483bb1ce3dfa8a3e3cb6756e370b5f6e2ae9235e27ba15be1864986e183165ee0f9ff72e0898042e0027c0edfa49711df0a03c4dedee97addf97ec1ddbaa750dda1126ddd9eb97add65a083dd5ee3a7dd53c111dd0ed021dcfed4a5dcf157d8dc9d17cadc7bf1c1dc70d9aadc4561bddc1ec7f8db886955dae2a5ffda9e41b8da85ff2ada457786da0e4098da0210d3d9f1bf8ed8ae4221d83a6b14d81d70c6
  | 8, 13 => 0xfc4ccb7cfc026e0bfbf60d31fbe771f4fbd52950fbccf520fb6d237dfb4a6e9cfb2ed2c7fac139c4fa9cb574f9fb775bf9b50ac6f96bd302f94a11a8f904ca64f8921239f86cc1d3f83a0ba7f82e31b0f81de6cef7ac190ef74ad286f6e84759f6ac8fc7f678a2a8f6642105f65f4c12f60a5262f5658a6bf40ad361f3f1549ff33846a4f3182de6f2b5c4adf2b164faf27c3805f120939cf112f692f0c4d02ef0a6189ff09c931ef0533a38f02feff5f0269217f01a6f86efe909f5efa7ec47ef508a3ceecfaee0ee9ed7b0ee80f1eaee75cb34ee4a28f1ee2bfc8fee11b441edf40bceedd6a083ed7b2118ed32607aed30ad92ecbe6c59ec619020ebbc3caa
  | 8, 14 => 0xffda6a15ffc2b8deff531865ff51aabafe99ab4bfe6c4d51fe394ce5fdb8b21efd3fa9eafcaf20ec
  | 9, 0 => 0xfc19eb1beb4dbe4de6675ac6d474a303d0f9f2e2b2d2a895b07544398f3271f6812fa48b64559dca5e4e04b84d8e30d0246efac40617a70d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x31040b808682c6420080000058c8200000000000c205c06250d32100400001900310032180535094016e1320a024803d910016105004000000000001f650005901401eca080b20a8020000000024409b26428086a00800003210d200000000001c204000000000000bb26002c60a00b218043406401ec20a0b208803c53214043500602c021a64200f648405885401eca100b212803d9430164350060a6428086a00b21804341240100000a221a40795604c8019004346428086a00800000000a102
  | 1 => 0x142060032006048c0400640a80718080000000d110300000641884000026514038c06326428086a00b2180454c9401a0b00869908030932140435006826428086a00b0580434c84010000000000008000010c32080338a0a1a64200800000000a104a4990a021a80200000c8048801b8a428086a00a0580434c84018e990a021a8029932140435007b24002c40a00b201a5010d401ec9880b18a802c8601494350068a6428086a00f0115320c4401ec990a021a802c8601153110072a409900320080000434c8200
  | 2 => 0x2420600604c9008c0400c0990011808011932406301002120301c6020041501410c04000000007080000c85010d30100102400246020032501320c04008080405180800000010d103001000b10260200354c8018c04000028a6410000115320413010031a8281c60200414c8410c04004c82a03180800953210030100000000000020031016314c0400c629282980801883041230100212640046020042505420c04008c828051808010d320123010021a8600460200000060488040000190091008008521002301
  | 3 => 0x21280a106020046141320c0400c620a0518080000000061000021a010146020043016434c0400ca1020718080081008063010020aa41826020063141414c040042908091808018835412301003128699060200324c8018c04000100c051808008103812301000006401c4000020454028c04000501c091808010541002301000000000c2060065085038c04000019082900000d90180a30100000001902000020484018c04000301407180800000001210000328828046020060105018c04000c82c829808018c41412301
  | 4 => 0x1b22081c6020040548304c0400c2a1a641808018c5150130100082200246020036500028c040086a0a861808011825406301000aa2a0246020021505210c0400641880118080181420023010030a4080c6020053548414c040064180091808010942006301001906000c6020063105410c04008c18207180800023500a301000b00a8246020046545320c04000d282641808001a1501230100300828146020040016404c040040a0a4018080115320c4301002286a10260200000540388040082a1a821808018532002301
  | 5 => 0x1aa6a024602006014d414c0400c020a07180800d8205003010021a6400c6020063105008c04000c82c86980801045010530100190a221a6020042016424c0400ca21a05180801182040e30100034a29906020062105048c0400a2a1a64180800000000a100001906a0246020020480018c040080a98829808018830406301003108280c6020052140434c04008628086980800020381230100182030246020050548434c04006a80403180800020180e301002028000c6020020495018c0400c4298829808018053509301
  | 6 => 0x1026400c6020042406048c04008299001180800d53110030100232628246020026454038c040086a18031808019521006301001b04282460200604c8100c04008c9900318080099058c53010000c070246020036085018c04004c82803180800d90500630100310628046020046440018c04004c80c051808018853501301003028600c60200604c8048c0400c620a031808010d4050c301000000001c20a0036441100c04006418809180800c80081230100318809906020021501210c04008202c829808018132006301
  | 7 => 0x232629886020032006038c04000d298829808011920406301001b04080460200654c8018c040060980031808018843402301002026418860200404c8008c04000d19009180800950080e30100230608246020053140414c0400caa100318080180434c83010000c0b1906020025402018c04006a99080180801805150d301001b005024602000000041440000c421a09180801050180e30100290a020a602006010d038c0400c29900918080000324c820000308a0990602000180a048c0400000280910080105320c4301
  | 8 => 0x182030146020046480018c0400c418a09180800143200e30100300828246020043406038c04006298809180801182041230100282869906020061509018c04002088005180801943040a30100190a020a60200514d4204c0400c022a6218080000058c12010022a8a00c602000010532080000c620a6418080002018123010021a6400460200654c8008c04006c882091808019443402301001906200c60200654c8400c0400ca99020980800c80080630100000070244020040406038c04008c80c05180800c803812301
  | 9 => 0x1aa6080c602006010d018c040020880071808018853505301002326080c6020026441038c04008ca8264180800990590d3010031a8a99060200304c0048c04002ca280118080188354063010022a0100c6020041548434c0400c098a6218080081434c830100132070246020026414038c04004c82a09180800d90180e301001b20b20a6020025406038c04008c8a807180801455010d301000000b21a4020043515320c04004080407180801054100e3010020a0b2086020026416414c04000101407180801014000a301
  | 10 => 0x3108680c6020046454028c04006c102091808018841402301001aa6a00c6020026441100c04008c9880918080099058c1301001aa64208602002040a048c04008c9900918080095250123010030a609806020040548434c040060988031808018841504301001820100c6020043416320c04008c92a03180800c10381230100212030146020052540414c040080a0007180801805250d301000000b20a4020041406048c04004a99003180801193140a30100300868246020036416204c04008c182601808008405885301
  | 11 => 0x1b20a8246020036406048c040084a8082980801182040a3010022a6400c6020020402048c0400c2a0203180800c932012301000040502460200504d4214c04004ca0003180800d925406301002326a0046020042402018c0400000a8051008008121012301001b2208146020043406048c04008c992091808010903812301002326000c6020006940434c04008c98a011808011535081301001b0428046020036095048c04004c80c071808018d4150430100230608146020036081018c04008080c09180801191000e301
  | 12 => 0x20a030146020046406038c0400c021a0518080119210063010030a86a186020046485038c0400a0a8082980800d905406301003108281c6020046081210c0400a0a8042980800d9104c4301002088a00c6020036514018c0400c098a011808014d53105301001900101c60200404c8400c04006099003180801193540630100282a018a6020046414038c04004c882091808009905012301003188a9026020046481038c0400ca20a0718080002058c8301002306098860200104c8100c04008c182011808001505012301
  | 13 => 0x1b28a014602004140e048c0400a4a908298080145404c8301002324a00c6020036481018c0400c6a0207180800000281220100102640246020040406028c04006c82c42980801495010d301003008a98a60200424c8018c04004c80c0918080145520c13010020a6a01460200464c5320c04008c1aa03180800003200a200000b28a00c6020046440048c04004a92820980800c80590d301003008a90a602006050c048c0400a2a0a64180801894050030100228a418260200314c4008c040000000000030011820402301
  | 14 => 0x230409906020000000000014000000409100801010080630100202070246020061081200c0400c028a8498080181420063010022a641806020062115104c0400c6a0280180801944140a301000000001220600434c1320c04006a9902098080105520c530100232408246020041481410c04008a9a84298080119310023010000c6a0146020020402028c04008c99001180801054100a301001820101c6020000016404804008c182641808010d0180a301002026a0146020041402018c04008c102401808000035012201
  | 15 => 0x21aa09906020026441210c04004aa0a071808010d50105301002128699060200620c5018c04004a90203180800400584130100192640046020050505320c04008c88207180800c10281230100232400246020026500038c040040908011808010d0080630100202a418a60200464c9008c0400848040718080101425003010023203024602004340e048c04000a828031808011921412301000324a0246020060545320c04008c8a801180800952500630100082848806020026441028c0400ca9880318080181434c8301
  | 16 => 0x310a2a0260200650c5028c0400809900318080101350813010020a0501c6020046494048c0400c41820118080188454c530100182620246020030402048c0400a0a908298080000058812010012a8081c6020030016304c04008481409180801455210d3010030a80a0060200354d4104c0400c42828298080141404c8301000342a0146020060485008c04000d28082980801053200630100232608246020046441100c0400829a84098080109420023010020aa299060200620d5400c04006ca0003180801191000a301
  | 17 => 0x20a6a10a6020040402038c0400609900918080181424023010032a8200c60200464d4018c040086a0a64180801415010d3010012a640826020062505028c04008c98260180800810180e3010020a0101c6020040505400c0400c629280980801954300630100232208246020026500048c0400c090a42180800414144030100102640046020042402048c0400000a809100801010280e30100232600246020061541320c0400829906018080180525053010030a409006020062501028c040000000288800018143002301
  | 18 => 0x202050246020036500038c04008282c6418080180454c930100212640246020046481200c0400609aa0318080101350853010020a60a086020063115214c04008c8a80918080185425083010018201014602000010932080000868040718080101435003010022a640806020040541320c04000022a6410180119214023010020a050246020030454038c04008c908091808010d404c83010031282a08602001050d100c040084a8086980801015210530100232608146020006854038c0400820a8091808018142508301
  | 19 => 0x29aa020a6020006948414c0400808040918080115520c130100302840246020036095104c04008c82a031808011830406301002026401c6020046485210c04008c9a809180801191040a30100182620046020031505310c04004ca000518080189404c83010020a84a086020040416320c040084804051808014953105301003106a882602004340a048c04004080c0918080105008123010031a849906020053148414c04008c828091808018143402301002324a0046020036481048c040082990071808018543406301
  | 20 => 0x102030146020032505320c0400828040518080101320123010023242004602005054c414c0400ca20a641808000005909201001820301c6020063115104c04008c82803180800c13200230100282a418a60200414c8048c04000022a64100000d940012301003086098060200464c1320c040000128091008018141402301003108a982602006050d430c04008c10203180801055010d3010030282a086020043402048c04004a90880180800c1414c03010018a809886020045548314c0400c29820318080189414c8301
  | 21 => 0x8a882402000010403880400001aa8010080000454c520100000a620a4020000109420804000002c821008000010412201000004a81c4020000002038804000002c42900800004000a20100000a421a40200000c9320804000020a82100800003200e201000002080c4020000041038804000018a429008000040481201000008a9024020000081200804000028a641008000040500201000008681440200000c5048804000010803100800004350c201000004080c4020000105008804004ca28031808011931006301
  | 22 => 0xa0a10402000009501880400002906090080000254122010000020880402000010100880400001880310080000314c4201000008a80c4020000105314804000021a4090080000320c4201000006400c4020000104028804000000c071008000021484201000004082440200000d420480400002808690080000454c8201000006480440200001010488040000202621008000041412201000006a01440200000020188040000280829008000032040201000006a80c40200000c800880400000040510080000504c8201
  | 23 => 0x2001c4020000109204804000022803100800004001220100000a0a18402000001501880400002906290080000434c8201000008481440200000c1300804000020a0310080000404c52010000064180402000000031040c000018a0310080000314c82010000084024402000010d0088040000014071008000051509201000000a8244020000100038804000020a201008000045485201000000a0144020000081320804000021201100800000180a201000006a10a402000010d048804000022a609008000035441201
  | 24 => 0xa0a0a4020000148414804000020803100800003040e201000008680c40200000c120480400002888690080000454c42010000040024402000014943480400000aa091008000020508201000004a00c402000014d4248040000212071008000041481201000008281440200000d5204804000002807100800000000e103000008a9084020000081038804000021a62900800003140e20100000609904020000054008804000020a641008000041002201000008a10a402000008503880400001824290080000404c8201
  | 25 => 0xa420240200000c841080400001a8011008000032406201000002000c4020000055300804000010801100800003001220100000642004020000145404804000018203100800001550020100000420244020000145304804000020205100800004500e2010000040882402000014121080400000820510080000424c820100000a2a184020000105038804000021803100800004040e2010000040a004020000095400804000010a05100800004340e201000008490a40200000d54108040000000640818000041012201
  | 26 => 0x8a8804020000114204804000012a82100800002050420100000a0a1240200001052148040000210011008000040406201000008a0044020000100018804000022860900800001548020100000608244020000095100804000022a401008000042412201000004080440200001443048040000288849008000010402201000000b1904020000094008804000010003100800002141220100000a09884020000040048804000010a011008000052505201000000b18a402000010c008804000012a209008000032412201
  | 27 => 0x86a124020000101420804000020a40100800003000620100000608144020000114314804000028286900800004500a201000004081440200000c5028804000020a8410080000414c120100000620244020000149304804000022a6010080000434c1201000002001440200001153248040000228209008000043485201000008498240200000d5214804000010a0310080000425002010000064082402000010121480400001aa0910080000424062010000086024402000014542080400002888090080000214c8201
  | 28 => 0x82a024020000109410804000020a86100800004350120100000a2902402000010940480400001880110080000314812010000086a0a40200000c1410804000021a80100800005350120100000409084020000105300804000002c209008000052501201000000a00c402000000004840400002808490080000424412010000082a0040200000c131080400001820110080000504c520100000a210240200000d4018804000018a0110080000420062010000084a0a40200000c11048040000282821008000035440201
  | 29 => 0x2002020000000214404000000040080800000010c101000000001c20200000003104040000000030808000000040101000000020a202000000002840400000006408080000414c420100000a620240200001412148040000212629008000043440201000008099240200000c530480400002024210080000214812010000086a084020000105324804000020a42100800004050420100000a2a1a4020000101304804000021a2090080000424402010000080882402000014d4148040000202861008000041441201
  | 30 => 0xc91010000000108202000000042040400000008688080000001041010000000212202000000040440400000006288080000000c0101000000018220200000001044040000000408808000000002101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x5c030581505013048110341003c0f038000340c02c0a01c09020070000601403010030080000400
  | 5, 1 => 0x98000100c0281f0942408c2206c140842007c02008100041e0381d0700300c0f06c1a00c190600b
  | 5, 2 => 0x740c0bc0a00c2e0b42c06c000ac0308c0f05c060080304c030a41e0a8290a02700c030001500015
  | 5, 3 => 0xd0030a43309c1d05c1000c0b08c0708c040202e0c81e0900e0701f08c310082e0780e0c0130b81b
  | 5, 4 => 0x40e43803c1a0b4370d80f00023000160503503c060341f
  | 6, 0 => 0x1380e1344b1304b06c4a124480384703c460003f114150384410c00108411003f0f81b0f43c0ec3a
  | 6, 1 => 0x1901b18c621846017c0e1783f1745c16c5a064590385815c0e078561545414c0f1480f144151404f
  | 6, 2 => 0x3c0e1cc721c40f054701044b17c6f038120fc6406c6e1b4151b01019c5f0486b1a8691a06719865
  | 6, 3 => 0x3c820008103c1520058054641fc7e0007d1647c1ec7a0fc4b1e478164770ec0f1d84b1d41b17c74
  | 6, 4 => 0x541e0389023c000008e234002305922c2e0388a2243f2200e21c672188512c4b12c5f0388420c1b
  | 6, 5 => 0x1903f2749c26c3c268992600e25c0007c6706c840380f2589506c940fc932481217c002440e0001e
  | 6, 6 => 0x2a01929c1512c0e298152940f290a3000a21500e284a00480e0386b0fc4b06c3a27c6b0fc1e0fc9e
  | 6, 7 => 0x2e4b82dcb6160b52d0b317cb207c1b054b103c4b2c067038af038ae1440e2b4ac2ac001f08e2a8a9
  | 6, 8 => 0x32067038c703c0e3180f12cc503819310c3300c23040f30044078bf03cae2f800144bd2c0bc2ecba
  | 6, 9 => 0x1e8d206c0e0545117cd11ac671ac0e3405f33cce12c6b0781b038cd038cc0000e32c15160ca2f0c9
  | 6, 10 => 0x540f1601e000dc19c1e0380e36c583684e0381b364d8038d7064d6054d507c15038d403815038d3
  | 6, 11 => 0x3ce839c421500e398e503800038e41f06707c6b0001538c0e038e2054150fc0e078e1380df378dd
  | 6, 12 => 0x3c41506cf03bcee19ced0380f0381b0380e03cec03ceb0001b17c4b3004b038643a8e900c1c1080e
  | 6, 13 => 0x144fc3e86b038582cc1f3ec4b3e8543e4f803c430001f03c0e3dc0e0fcf63d41b3d0f3148003c87c
  | 6, 14 => 0x4190541103039021f01b03c0e4040f000fa3ecc007c5420100038193fc1b14859078153f81b038fd
  | 6, 15 => 0x44c4b4480e22c1503cab4451012c0f0010f4385f06c0e1bc0f0710d4310b0380e4288919d0942107
  | 6, 16 => 0x520380e0540e4705f3a51b17c0f0000e2f43f4691945cd0461174580f0fc1b454583680010914
  | 6, 17 => 0x384b49c0007c1e000a312c0003c1f4981b164ed495240541b48c0f0000e488004852047d1e0391d
  | 6, 18 => 0x4e13719c0e4d9354d1334c9313e4004c00f4bd2e1612d4b01b4ac7c4a87c0540e19cd34a4824a00e
  | 6, 19 => 0x5180f514ca03d1739cca1f04b510153594312d42505402a85f06d3f17d3e0793d1ac0e4f13b4e939
  | 6, 20 => 0x300155455012d4f0552f0541e17c0f5394d03d145314b2ecb9528b712c732d40e525480787451cb1
  | 6, 21 => 0x19c7a574b04d467078e53906b5715b03c671f00e568150395956157055565540e550e354d520702e
  | 6, 22 => 0xfc0e1600e10961000c019c845801b17c1c0395f1ac6b0780e0541f19d0b190120003e5780f03c54
  | 6, 23 => 0x35a44b12c0e4a81507c0e5a06b59c0f598d15940e0000e5901b06c8212c0f129635884b000b0
  | 6, 24 => 0x5d57417c0e5cc721c40e07d7207c2003971038fa5c03f1b51b19c1e5bd6e5b56c5ad6a0b842000ac
  | 6, 25 => 0x397d5f01b3e85f12c0e03c155ed710540f0000019c8040c675e87c12c9040d2316579489785dd76
  | 6, 26 => 0x6006b19c9112d7f03c1c0000f038901504212c0e0017e2312b1f06b164892248731c3a078153e00f
  | 6, 27 => 0x6398d1640e1bc000000f6309b3a98b3948a3898a25d890fc8462187038e461985611836080e6040f
  | 6, 28 => 0x2bc4b00196654ac19c0e000580802e03c6765193648a845d910559006ce52c0b60385f63c1b0005f
  | 6, 29 => 0x110bf2b8d003d9d0799c66c58669990000012c1b2e0572d9036604b120b2054eb1ad9719c0e03c3f
  | 6, 30 => 0x69c001501e699a533c1e1800e1ada468c2e328bc3241e3285712da203da16800f05454054c167d9e
  | 6, 31 => 0x6c0d10542e5544b6bc031d41b3646d0380335c0e6b9491ac67039ad439ac3b5ab03daa6a40e001a8
  | 6, 32 => 0xc06e40e17db8165b76d8150381b3d00003c15039b50543f4f8202c00f6d06f0385f6cd0c6c9b1
  | 6, 33 => 0x6fdbe1ac191ac59190006f41203d1d0386403c643c14e6f03f12ce64d01f19c1512d1b6edba12c15
  | 6, 34 => 0x3c1b3c8003c00e71c4b079c612c4b1ac871adc57101f19c4b70cca19dc20fc0e7042006dc00000e
  | 6, 35 => 0x738301ccb0735362e1cc1f81e72c1b17dca31dc97205f0381e03c000383f03cf5078583d1bf1480e
  | 6, 36 => 0x3dd9420ca41c6719c007601f411d706dd6038150b9d53e8fb751d3039d203c80401d106dd0369cf
  | 6, 37 => 0x7800377cfa0540e12dde00073329dd0380e7705f03c0f1acc512d0a224c42240040ddb190687684b
  | 6, 38 => 0x4b8207a5e80fc8a0fc1e12d0303d192e1e7054004bde6454d3160b27941b791e3055e244c007840f
  | 6, 39 => 0x7df3151f2395f103c1515121325201adf012c86079ef7b9ed7b1eb0000e038c112d5803d1c079ea
  | 6, 40 => 0x6dfc03dfb7e81503c671b0a903c7c17df97e00018c627dc0e1841f165f60383e7d44b12d24575f4
  | 6, 41 => 0x80a0106d37801ff039fe054201aca5150644d80f22503054300781f12d2f0543b7f46b03ce40380e
  | 6, 42 => 0x383f03a0d830800390f82e0a50e09039401b458822078181b81604160150380e06e030fc1b14538
  | 6, 43 => 0x17c0f12d50852130021200c3b844441acb0038892cc581acea19c7c8406b0380e0020f8380019c3f
  | 6, 44 => 0x8700e0561b079b86f058868b007e195715b19c0015158860ca39217301541661619cf203c1b8540e
  | 6, 45 => 0x7c640001f12c7c87c0e3a4150fe1e5884b06c0f06c0e57c0e3643f1050b8748e0012a2443f081b8
  | 6, 46 => 0x88e22100a82184b59c3d03c4b03a210e966344000781b5740f17d620383f054e10fe2007cca2e89b
  | 6, 47 => 0x2c9e48980e03c4803e25160af4bc5f12c1f000433b8e60380e03c15152241f80306c1b0ed13724bb
  | 6, 48 => 0x1f0ca17c0e039248b85314a2d8b1785dc6707c6b6a01e8ae2a1380012c150ce2919c0e8a0533ea27
  | 6, 49 => 0x8d63403a330ea32774001480e6e00f1a815038030b8641941b3e85f8c43f8c03f0381f8bc5f1bc58
  | 6, 50 => 0x6158417d828e04b420586023740d500787903c1f03c0e1d0640380035c4b40400799dd8d87907c00
  | 6, 51 => 0x3e3d0fc0f0388f0398f63a3c1b48b0540e17c0e03c5206c1e7d9201ac00224198ed88038108ea39
  | 6, 52 => 0x91c0e9180f9141e03e4490e4212067039504e4001ae4112c0f25415900158fe3e3e81b0385f03c58
  | 6, 53 => 0x93a4d9300e92c4b1f24a15cb006da23d5dd19c1b19e490564803c0f290a3570000799d06c5803864
  | 6, 54 => 0x9525303cb7038b503c0e2cd00150b11906b6a00e03a522ad33180200001e0fc679444b9400393caa
  | 6, 55 => 0x79b52a25b0ea5a06c4b06d3803e594dc0e2f015300752c25895e5675e5503945078bd2ecb90001f
  | 6, 56 => 0x9884b3280e36a611041519e603c064039196e25f3525e06c4b1e8d21f07c50cf49741503cd006e5c
  | 6, 57 => 0x89a6c03a6b9a803192699a267039b89980f054e20b84b9943f03dbf1500006c589901e0566303841
  | 6, 58 => 0x3985596740380072e737205f0392f9ca7174e700566f07c1506c0f39e6e0000f57c159b50b6fce5
  | 6, 59 => 0x31000038001bd5b3be7a2c01f3b44b166799e1d70787c752770001f3ae294d0da2c2769d4671cd36
  | 6, 60 => 0x790159fc643ec1b03c419f867055dd3f8009f45d039b803a7c3e02e50c1e06cc51900f9ec6712c1b
  | 6, 61 => 0xa14f40485f4305f1ac1506d2e7a400a128338403a097b79c0e5f81e039d734e1203a8107c157f680
  | 6, 62 => 0x3a8b7e10012c63189f71840ea283f12e893e98ea228722c6007a8643c3f03c827744b8641b21854
  | 6, 63 => 0x12c0e48a130380006c1b12d1d12c5f03e0412c646fe8c081fa46c672c06c12ca94e40e0380003d17
  | 6, 64 => 0xa44580380e19d2b0012a74c1567a9006e041600e0fddd0541b6fe8fa38670c01e12c4b07e8d59923
  | 6, 65 => 0x84a95a50b3038585084b06d9da4cc15c45817c4b039785dc154d45f0380e4d0f9038da0401515292
  | 6, 66 => 0x515240f12dc8a5c0e06e192c03f6a0ca0380f0fc005080e300543000f4f80e03a964f45f1900e
  | 6, 67 => 0x3a464a7cd5a7812a741f87841a71d403d2fa6c190394ea681b0387c4517123a996c458a60b64a83f
  | 6, 68 => 0xa847c0381b17c1e039353940017c005880e1bc0e03c4b0800e55c0003cba8855d0386ba801e4d00e
  | 6, 69 => 0x1f00e57467
  | 7, 0 => 0xac6b0abc00abaad152acaaeaa8a6a903aa812c1f07cb0a9c64a9aa50fc0ea92a305467a88640783f
  | 7, 1 => 0xafc0e03abeaf415af00eaeebaae6b807c7c1640e000150381badc15ad80ead6b4acc7c039b8ac815
  | 7, 2 => 0xb000fac6c9b22c7b1864b141fb1015acc0f0fec30380eaaec2b000e03ac103ac0054541641fa8c41
  | 7, 3 => 0xaa00e0541503ad2b440e06ed0b3ece7754703acd03ea30381503accaa5b8b2eca0380e12c151903f
  | 7, 4 => 0xb62d703867b58b00381f038150381503ad10380e03815b5442b500e40c0e12ec6b0aa41f2bab4c1f
  | 7, 5 => 0x5f12c0e056bbb7c1f07c0eadadd166de03add054b02c2dc1084bb6c0e056d4b683f07ed912eb7
  | 7, 6 => 0xb503f03abb40ec2b968d056d3afc4107ee407e290541f07c4b07eceb8ee2b86e0b6c15b46a90000e
  | 7, 7 => 0xbaaa8aa4150001507eb103ae9192e803ecd16415b181503aa407c4bb9ee61f2dd03ab2b041f03815
  | 7, 8 => 0xadc1b0381f03ac30fed706c0ebc00e6e015bbebbbb80e03eedae80ebb00fbac000540e07c4bad80e
  | 7, 9 => 0xbe06703c15056f7ba40eac41bbd9c6aa6c510af506c4bbd01f03af3192c7bc80e1904110400056f1
  | 7, 10 => 0xbbc151070105700bfefe03842bf41fb16fc12c1f0541fbec0eaeafaba2f90386b0380e0381f07ef8
  | 7, 11 => 0x7c67b54150562906ec003af103ac1b3705a9c1bad859056f81f304c0cb003b02c0afa0543f40c15
  | 7, 12 => 0xa901fc281f0540eb8ed4beab11f309c2307bcc00b08b012c000540e07c000541baeeabc180e1ac00
  | 7, 13 => 0xc4b11056c61ac0ec401fbdc0e17c15b141540f05056ca0540ec3eccc381fbac1f07f0d03b0cc1f0b
  | 7, 14 => 0x54000001f0380ec541512c0ec500e0547c38454b76d10540f15015b46b007f0ea900e07f130385f
  | 7, 15 => 0xc3f11ac71caa8ea03ae4c5015039dd0384b03b1b03ab61aed3c685fc6718c5f16038150541517db8
  | 7, 16 => 0x5415b4721c801505400c5059c7c0ec7adbbe6bb192b30540e19db81531db000e2c04103ab803ac5
  | 7, 17 => 0x541b05700ad81503b2607c0eadef80381503b25c1b24aa6f9b140003edec8ee517f2212c640540e
  | 7, 18 => 0x380e03aa407f280385fbb80e03815c4ecec9ec00380e166b617ed007ea8acea40381f51c1fb4ea9
  | 7, 19 => 0x2cd07f2e07c0e07ece0381f0571ecb45fc62a903b2c108150572bca815ca4150380f0fc0e15214
  | 7, 20 => 0xccb31b001f0540eb00598a6f877464a88eac3ee32c1710380e03ace1f01fcc2f9cbc0eb4c1f00015
  | 7, 21 => 0xc86a5ac6cc0385f12f3603b35b8c0eb8eceb005f03ac0cd171acac107c15bf40e10af8b973300067
  | 7, 22 => 0x39dd2c2fc3840eb080ecec0e0381fae86403b3aac41fccc0eb197119c0e03815ce6e40380ece337
  | 7, 23 => 0xab80ea9f3e07f3d40ea3ac6a203b3c166d019067b4415aa41f19c0eb90156e04b1f00eb000e0380e
  | 7, 24 => 0xb1c000381507f4303ad1ba4150381f06f4203aba056edc6ab707c5faa40e07f41056d803b40cfc59
  | 7, 25 => 0x3c670380ed1f460540e17c4b0380eaf313d14b0aaf0c03c0ed1067c281f03b3ab733b0381f03c54
  | 7, 26 => 0xc2ad3aceb1b92c103b4ab380e03b497740e1931e3a80eaa4150fc15d2348b1c0e0544b6e082056ae
  | 7, 27 => 0xbaea603ad412c15ac44b056e403ac2b640ece01f07c00d300e0380ed2c002c01f03af30385f2c00e
  | 7, 28 => 0x7c15056bb03ac1b6ab012c0eb9318ad2dbd380e07ea2c281fb183fb00000541b17f4daeecf19c0f
  | 7, 29 => 0xad80e038150fed1d4467718590001f0381503815bdb50b781f19ef340ea3cf74f056dd07c41ad859
  | 7, 30 => 0xfec67741f05735af0150380eb6c64d2082aab2cd4903acc0eb81c6ba74bd374112c4203ac6c5ea9
  | 7, 31 => 0xbe00fb000eaeed003afdbb81f8a40e7006700171d407c12f5303aedaef31c0ecd0381f0540eb5efd
  | 7, 32 => 0x5415b881bb42eb038b020b540fc00b32f90fc0e03af8b081fb62b6aa01507c6407c15cd43fcec0e
  | 7, 33 => 0xc3308d6415be40ec1464191dd06c42d601bd5c0e03b2b03815c7aa40557177756b02c5d540003867
  | 7, 34 => 0x38b0b474707f5bc5467be81fd6ac807c4b49f2abe00f0780ecb6ca03b2c056ce0541505614bd815
  | 7, 35 => 0xd740ea935cd44000381e0381b0381fd280e0546703abab8cb0b02c60541fb480eb600e07f26af40e
  | 7, 36 => 0xc200eb4c0f07c15adc15ad80fd66bb0380017c590575f0384b192c61f2fbd78820fc4105415ccaf3
  | 7, 37 => 0x12c1512c0f0380e0385f056e4038151f30603815c7a8d03adb106e307f57aa40e07c0ec141f03ae1
  | 7, 38 => 0x3b1d0387c1af65056ec12ee4b0364ad815aa6daaa015b04b0d7763d8b611080e10b60bc80e12c3f
  | 7, 39 => 0x1503b1e07c4206ec00380e167656e06b1f35b1040f1676619c0e1900eae00ed5eb703ae103ae4
  | 7, 40 => 0xb785f0000e17c0e1aec1ad31eb900007f2406f4a07c0fcccb017f6803ec7aa45419ecfadc0ed9c5f
  | 7, 41 => 0xdaac3aaec0054151f3690ff0005400adc0ec7aef12ebeac41f056b30380ec16b803c0e19c15be01f
  | 7, 42 => 0xc12d7db01f0385f03c0eb381f12c7c0381fb3b44daec103ac7b3c1faa6d4b6415b36b3a92c207f4c
  | 7, 43 => 0xb381512e8dc36cf03b6e07c0eaa40eac00ebd41506c7cc181f07c0edb4b017c1f03aa3b0ed30380e
  | 7, 44 => 0x40ec12c357b641f03ac0b5c0edc41517f25c95dd192d107c0eb4c0e106e315370b4f6f056c3d2d03
  | 7, 45 => 0xdd41503b740381503b3b5c6d91646bbcab003ac617c0f07f730380e0541bdc842be0150573a0546b
  | 7, 46 => 0x1071c0540e6e01fde40ec5edede1030380f12f2919c0e03f77dd80e0380e03864b86d10fc4bdb815
  | 7, 47 => 0xb900e07c1503815bfc0f0540e19f5eb140e7746bad80e03815bdeed4400eb36a907ec60380ebcb39
  | 7, 48 => 0xaceb2b0415b60150380ec2b5e51c4b17c0e2c015aa6debb6d31641f07ef9ce77803abc03f7703815
  | 7, 49 => 0xbff55b4042c6800b2f7cbe40eb201fb780f05415aa01503af710ab1def7acd059b16a6b4ea905737
  | 7, 50 => 0x17c1f03adea9ee507c1bbe03faec67b1c1f03b7f03b5edfb7d0380e1af4b0381f03b572c2bb07c0e
  | 7, 51 => 0x10ab0aa6a6d16edd17002c2c1e046706c0ebcc0e07c15e003f1901507ef112ec11ac1fbc80ed2c0e
  | 7, 52 => 0xab0ea0540ea630fbcf8403c6b0540f07c150381f07c59e0eb1cc454b46ba03eb3e080e0543f05442
  | 7, 53 => 0xc381fc8415bdb8419efcb6042d3c1b03b580001be1859e14000033cad8150380eadea4038150571b
  | 7, 54 => 0x380eae84bd9c1507ee51900e03903adb87c2f15c300e40c67b001512c0e0380eb6c1f774b019c6b
  | 7, 55 => 0x381fe1f1eb0067b880e03ab603aa806ecdc733ecd714b633503b3019c0f03ec6038150001503815
  | 7, 56 => 0x6e00fe281fc7b1cbfee5e26f80381f0383fc82e40380eb76b3b1c0e166d8e20156e015bd415b02d1
  | 7, 57 => 0x7eeab92f80380e19ecd19c1fe2ecf03ec0b140e056a906eb7d24b0cb40e03b27054150000eb4503
  | 7, 58 => 0x3815cf38c12c1503815b030daec0ec9efd40c4b05728bbb771044bd2b3007c0e056f9ce354b4c0e
  | 7, 59 => 0xcc2f9b4c54b681503b2ed96b7056e303815b3b63b7015056c217eddb6c67aa40e03b2d10aa9c7f65
  | 7, 60 => 0xcd6aae3415d8aaab8ec70541507c151900e1040e03ed003af603eb503aa203b77bc81b0380e07c0e
  | 7, 61 => 0x7c1f07f8f0380e03ad0b0ad0cdc1fddc4bb878f19ece03c8219edbe3b58cd229a901507f0c1080e
  | 7, 62 => 0xb172103ad3d900f07ec0e4acd05791700596e00e0540e05467a62c12c01f19f3319c0ed4ea903b90
  | 7, 63 => 0xadc6740eb206db80386451ed0078150380eb7c0ec335ed180eb92c2038150fc1fb741f776aa03867
  | 7, 64 => 0xd440eb16ed07ec5af80eaa71bb3ddd03ac30381f03aedd000e12f1119c15aa00e19c0e49c4bb441e
  | 7, 65 => 0x19ebcd306405503c4eb3d8360c7b56b5c0e7740e0000ec545905786056c007ecdd0c00b1393d0ac6
  | 7, 66 => 0xbcab7afec717f951f2c6150820000e20adee500eacac1039471ac00039c0d1ac206c0e03c6bb0867
  | 7, 67 => 0x540fb980e054150380e1905fbc0150384b07c59c8783ce41f1af4b0ff4fadc0ee4ce10381fac46b
  | 7, 68 => 0xd7c0ee5acd03b4d07f9319f4b07c0edd84112c1fc75b8cc357d30150541b0541505459c0b0cc6b17
  | 7, 69 => 0x776bb17c0fd541f5c6a21f00e1647cb3ae40000eb14150fc0e07ec3cb397c2b4faa70fac000d9373
  | 7, 70 => 0x3867c334f0380e1f2b0054ea056ba0541fbcf79056c303815adc150381e1aedb03ad707ed3c840e
  | 7, 71 => 0xcb1710570703acd12ddddd80e17c1f12c5f40c670384b0fed403ac003c0fd36c20577cd8f78aa6b6
  | 7, 72 => 0xbeb530540ecc2f90546707f99aa41505752e600ebf6c61640ebfc0e03b0607edb03ab60000eaa6a8
  | 7, 73 => 0xad84b03b78056a806c3f03c1b03ad1be064e6c3fc7ad8bcc1510b7803b9a0381f12c5f774150541f
  | 7, 74 => 0x12eede3c0eb600ebe00e12c67b086707f53d180e03aceacac10546703ab803afab0815e6c0e1081f
  | 7, 75 => 0xbe764bf305aa81b03c15b000e03b41b771eb7ee703c00c00b017c0e8501faf6c5bb757e701fac70e
  | 7, 76 => 0xbeb7fafc0e49c0e00361be2140fedb1641fa9c7cbe2ca0541f0540ecf44b06c0ee741f0380e0540e
  | 7, 77 => 0x19c0ec6ed8056c0e151019f190381fb02d203aaac180e0381f0380eb6ed1e7c0e40c0ed1d031af9e
  | 7, 78 => 0x1f04b0383fb400eb1867adc4bdaaba0541faeea20540e03b51bb4b0b186703815dc4150541fc9ac0
  | 7, 79 => 0xd92d01930640d0303efb03841b8eddbe00e1ac0ebd6b703882b9ef903c0ec201fe800e03aee0540e
  | 7, 80 => 0xa940ec901b001b81040eb634a07c1519397a904be16c003ae3bcef603ae4b4c67bcc15b33900380e
  | 7, 81 => 0x10b15b4edb2c00eca80eaa50303b280541f0578ee869807ece0575d0541bd841f06c5f0386703b67
  | 7, 82 => 0xdec0e1903fc86ddbd41fb02c0ca8156e04bc82cd0540e07ebb6e00e03ae6d401fd941f03ae412c0e
  | 7, 83 => 0x8a6e610b120031cca6c10380e0574ec700e03c15de80fad81f12c0eaa2c705415adba203b8f00367
  | 7, 84 => 0x3c0ed2f1e03aee2c369bf741e3867aa80f07c15adc0e0381eca81b06fa312c156e38e03b6f0381f
  | 7, 85 => 0xaa41fb92c219f0603af8db40e0380e0381fdcf040384bc2c1fb9accddc4baecb01935fd205fb02c1
  | 7, 86 => 0x19c0eb4ed1ca00e03abbdbec006c64d2eb103aaf07ead0381f07f2105415b3a29b3fa4db84107eb6
  | 7, 87 => 0x540007d03bd6a4b533a1ac0e03815e947c03841b0815afc15af6b310415be771ae40e07ed007c0e
  | 7, 88 => 0x380ed080e07c6b0381fa8ef5b180eac0000380eb146403ba6b737312ebdb904bd62e1b001f17ef6
  | 7, 89 => 0x381b0541b03b2807ec503af817f7803815056c0056d170346dcf9351ddd0381fb8c670381503acc
  | 7, 90 => 0x3b9407ec50380007ddd07cea079b807eb30384203b7103ac6c7815aaec103b63b501f07ec2db6ba
  | 7, 91 => 0x380e07db8acac1e4f06beaedbe415b16f00571be2b39de00e07f890540eac04bc46dc0540ec804b
  | 7, 92 => 0x381f0000edef7a07c4b0541ea36d303b6b038150380eb62b1e3b5eb03050540e0380eb471ee9ea9
  | 7, 93 => 0xd604b3a80ed2f52d3c420000eac4b000353b2c0eb600e056d70570db92de0380e03ab2b06a8c92db
  | 7, 94 => 0xc300eadc0ee041b1f00e056b61f00faa2f01f01f3ab80def6f0381f12c1f03aeb07f380380ee12ea
  | 7, 95 => 0x540e07db80545412f31d2c1517eb371b8617c0eaa0150540eac400e6ac3a9ab7ad38103abac3f80
  | 7, 96 => 0x3ac23aac10380eadeccb5efd03b3d07eba03ad1ba10319ef3e12c507d030546baf80e07ee9d580e
  | 7, 97 => 0x7c1503f300386712c0eac340bd80ee66dd03b030380eac00e166e0b8815b5c15be2d4c6c0ebbf33
  | 7, 98 => 0xff40c300ebe00e03ac00380e1ac1bc681fbbc5903adb0541507c4bb36ca0380f03b2bc181503c4b
  | 7, 99 => 0xe1c150386badaa4aa2cd03b3e0541b0fc0e0544b07f300ff0d0380ea92d1002fa12eb1d601f056c8
  | 7, 100 => 0x1af1eb0f7807c0ee27a8d400eb201507f460380007f31056b0d4c1f0380e0ff53b8edd2c321776b7
  | 7, 101 => 0x40ed207c67aa41b07c0ee4527d26f7ba2f803815b63a9aa81fb183fb9103192e00381f6e38ab740e
  | 7, 102 => 0x3b36c46c06e327056aab92c0d86a9e287cb4f89abf54aec0e0380ebe317aa6ce0380e03c0e07c0e
  | 7, 103 => 0x4b03adbaee29aa41b1f3aa0381fd541fd96b710b150031de380e06f780546b03ac01040e0387c
  | 7, 104 => 0x576ead40e2c32507f240381f0381faa84b03ad307fab056d007f22776da0381f07c0e19c1f07f40
  | 7, 105 => 0x578e0540eb301f20800b300ebf85407ed007c0eeb3070380eacc1f1f362b8c15ba527ad80e106a4
  | 7, 106 => 0x56ceca83fb100e0540e0386b054b00fec212eb7b2aa4e380e12c150380e0540eddc4b03859c8b4b
  | 7, 107 => 0xacc1b054151f2c20380e19edd03ac6eb8151f2ed0384bc46f606c6707f9103af61f3ad1ac1ed4c82
  | 7, 108 => 0xe3add03bafac6c3dbf7cadec110ace0fc15acd710380eb000ee19b88a40e05415b7d71a9441b9b50
  | 7, 109 => 0x56c3b1b56056d7039dd03815b880ee18150387c03c0ea940eb32c40572112eb103acd0546b40ec3
  | 7, 110 => 0xe380e386b107f1a07c0e4404bac815b074307c1f07efcc100f0540eb901fb06e5ca97171adc03c0e
  | 7, 111 => 0x380e0381f07c0ec085f0380e07c1fae83f06c1baa73d07f30c59dd07c0ecf00fdd04b0540eb400e
  | 7, 112 => 0x56d8b733bc8355acf87d7c150fecdbaec20541505793d2c0e0001b0546b03b1a07ec5aeaf307ec1
  | 7, 113 => 0x8a45fb187c0381fe66f60380fd5769da6f6b1eedac81f07ce105415b931819db803800107450381f
  | 7, 114 => 0x7fb11640edf064056a9aa00eadc0ee7ed407f4f03b1e106c2ac00e0380eae864e384bb6eae03fb0
  | 7, 115 => 0x3ad303ab617ed403aa80380e03ac207f38c1c3f07ac2dcb2803b76a8d0303800056f10540e03b2a
  | 7, 116 => 0x56c403b64057a6776d103ac7c600e038b00541503c64e64676e0596e2b9d4842ec80eb786bbaf0a
  | 7, 117 => 0x546403815b45b840c1fc145f05731c788207c1f1af2eb32de03b49057a7e640e06f1ed3aa7b7707
  | 7, 118 => 0x3b64b5fa2cd6c003b0fd06ddc92deaa40e1aeaa1044bc02c6b82d4bdb8fbe07c03ad812f3703b42
  | 7, 119 => 0xdec0f0380edc015b3dc012c7cdec0e85015b02c8acac1d40000381f0381f002dd0381f07c0e0380f
  | 7, 120 => 0x3ee20576ab42bbb184bb8c1fb02b307d03c980fc6c1f12c0e4430fc4f1903c1fb36aaac40e1644b
  | 7, 121 => 0xb9ed1b300012c1f03a98d635703b2bb9c0e0380e1640ebb773776f90387cb1815aa3b3774150001f
  | 7, 122 => 0x3aa4acace03b8503ae3c7815bdad1aeaeac56c8a341507ee407f9cb43001901fbd6b719c64c7815
  | 7, 123 => 0x1507ef9a633e002b603c0ec40157741f055ddcb34a038151f2c507c54b4db81046b05750b604b
  | 7, 124 => 0xcc41b03815b2f0eb36ce1044bb4eee07b2619f6503b59b28150380e19c4bb3733be6d7bec1f0380e
  | 7, 125 => 0x3815a8afdca41f03b71d3815c300eb204bb001b03b28ba01e03bb4d64007740e03ada06c1503c1b
  | 7, 126 => 0xe0380e078671f38eabc0003b340541f0380e03aba03c1507f631aef710af803ab119f60c180e
  | 7, 127 => 0x56e3c2c1f056e6c3b8ab02e2bc80ed23570578903b190381bb900ed2f89d880eb76d3
  | 8, 0 => 0x541503bc00380e0380eef80e0380eefc0e03bbeef44bef01feec0eee80eee7b803bb7edbb512f8e
  | 8, 1 => 0x380ef140e057b9057c2f138eeec1f07fc3ed41f07fba0381f0541f057b907c1512fbc0380ef0bc1
  | 8, 2 => 0xf2bc407c15ee41ff03ca07fc5f240eed7bb03bc8edbc70540eeec1fe3815f1bbb03815efc15f0015
  | 8, 3 => 0xf27bef300eef7c2f040eef3c7ef41f12fbe0540ef2f8eed7b912c150380eedbc6f1c15edf8e0541f
  | 8, 4 => 0x3815ee41feefc1f03c803bb612fb607fb707c15ed7b7f081507c0eedbb803bbaef40e07fc8f03b6
  | 8, 5 => 0x3bb807fca0541ff2fc2ef84be380e03bc5f301f057bff0c1feec150384bf2fbfef3c6ee78e07c15
  | 8, 6 => 0xf0fc0e380ef1c1503bbd0540eeefc603bb5ee00ef100e0384beefcaf301fee7c412c0ef181f12c1f
  | 8, 7 => 0x7fc1edc0eef81ff1bc3edc150541507fc005415ee7c8f27bc07fb6ed44bf001ff27bdf1c15edbbf
  | 8, 8 => 0x7f8ef2c1f12c15e3815ef01ff2c1fee7bff2c1f038150544b0381fed7baf181f07c15ee7ca0380e
  | 8, 9 => 0xed80ef13b80578ef080e0380e0540e03bccf0bbdf23b5ef81f057b6edbca0541f057c0efc0e03bbc
  | 8, 10 => 0xf07ca07c1503bc7f2fbbeeb8e07c1f0541ff040e12c0eeefc403bc5057c1eefc007c0e07fbe12c1f
  | 8, 11 => 0x7fc003bc0edfc9ee41fee00e07c0e0380ef0015f1fbff0fbaf27cc07fc007c0eeefb903bc7ef7c1
  | 8, 12 => 0x57c5f0fc5ef80e057b503bbc07c0e0380e07fc407fc4ed41ff140eed7b703bbdf2bc6ee4150381f
  | 8, 13 => 0xf080ef1815f23cb0544b057b60541fee7c7ed84b03bc2f201ff080e0380eef78eed81f03bbcee415
  | 8, 14 => 0xe381503bbaf2fb9f27bbe380ef001fed7b5eefbc03bc107c15edc1507c1503bc1eefc003bbff241f
  | 8, 15 => 0x3bb7057b8f17ca0540e03bb9ee00ef301503bc0ef00e07fcced415edbbff13bb03bcb0381fe380e
  | 8, 16 => 0xf23b6eec0e03bc007fc3ef7b70540ef1c0e0381feec0ef03c5f27ba07c0ef101507fc7f040eee7c2
  | 8, 17 => 0x7c0eef3beeec0ef000ef1bc807c0ef27b803bb607fb6f2415038150380e057c7f23c30541feefbb
  | 8, 18 => 0xef3ccf2fc30578ee3bbfee7b507fb503bcb03bc2e380eed7bc03bca057c5ee40eee7c5ed7b703bc6
  | 8, 19 => 0xef81ff041f07fc1f13beee01507c0ef201feefc2ed80e0384bf33b8ed81fee00ee3bc00540eeefb6
  | 8, 20 => 0x3b8ef0015eec0eee3c7f0fb90540e07fba057c00540ef2bbeeebbaee7c7eefb5edbc112c15057be
  | 8, 21 => 0xf17b8e3bc6effb9effb70381fef41503815edfcc12c4bf180e07fc0ee7ba057c003bc9f0fcb03815
  | 8, 22 => 0xf0bb6f284bee78e038150381fedfb607c150380e07f8e03bb5ef00e0540ef2815f33c8f17b5ed815
  | 8, 23 => 0x57baed41ff33c8f184b07c1fef81503bcceefc103bbd12fcbefc15e3bc80381fedbc9f0fb5edbc8
  | 8, 24 => 0xe3bc0ee4150384b057bdeebcbee3baf0fc0ed7c30381ff138e03bba057bbee3b5ef7b50541f03bc1
  | 8, 25 => 0xeefb712f8e057c1f17bfe380ef03c907fc4f13c5f0c0e07fb9e380e057c7ee00eefbbfee7b603bcc
  | 8, 26 => 0xf104bf0fb5f000eeec0eedfc8f0c1ff001f07fb6057ca12fc60380e03815057cceebc9f13caf181f
  | 8, 27 => 0xedc1ff2fb5ee7c5f1c0eedbcae384bf2fc2f03b9f27b507fb6057c203bbde380eeefc603bc712fbc
  | 8, 28 => 0xf33c107fc0f27bb12c0e03bb5
  | 9, 0 => 0x12c4b12c4b12c4b12c4b12c4b12c4b12c4b
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 1000003 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_61 roots_61 7 s ws hint
  | 1 => checkCutEntry dom_62 roots_62 9 s ws hint
  | 2 => checkCutEntry dom_39 roots_39 6 s ws hint
  | 3 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 4 => checkCutEntry dom_38 roots_38 5 s ws hint
  | 5 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 6 => checkCutEntry dom_60 roots_60 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 1000003 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 1000003 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 1000003 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 103 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 103 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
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
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1440 : ∀ i, 1440 ≤ i → i < 1451 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 1440 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1451 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 z6_192) (range_split z6_208 (range_split z6_224 z6_240))) (range_split (range_split z6_256 (range_split z6_272 z6_288)) (range_split z6_304 (range_split z6_320 z6_336))))) (range_split (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416))) (range_split (range_split z6_432 (range_split z6_448 z6_464)) (range_split z6_480 (range_split z6_496 z6_512)))) (range_split (range_split (range_split z6_528 (range_split z6_544 z6_560)) (range_split z6_576 (range_split z6_592 z6_608))) (range_split (range_split z6_624 (range_split z6_640 z6_656)) (range_split z6_672 (range_split z6_688 z6_704)))))) (range_split (range_split (range_split (range_split (range_split z6_720 z6_736) (range_split z6_752 (range_split z6_768 z6_784))) (range_split (range_split z6_800 (range_split z6_816 z6_832)) (range_split z6_848 (range_split z6_864 z6_880)))) (range_split (range_split (range_split z6_896 (range_split z6_912 z6_928)) (range_split z6_944 (range_split z6_960 z6_976))) (range_split (range_split z6_992 (range_split z6_1008 z6_1024)) (range_split z6_1040 (range_split z6_1056 z6_1072))))) (range_split (range_split (range_split (range_split z6_1088 z6_1104) (range_split z6_1120 (range_split z6_1136 z6_1152))) (range_split (range_split z6_1168 (range_split z6_1184 z6_1200)) (range_split z6_1216 (range_split z6_1232 z6_1248)))) (range_split (range_split (range_split z6_1264 (range_split z6_1280 z6_1296)) (range_split z6_1312 (range_split z6_1328 z6_1344))) (range_split (range_split z6_1360 (range_split z6_1376 z6_1392)) (range_split z6_1408 (range_split z6_1424 z6_1440)))))))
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
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_784 : ∀ i, 784 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_800 : ∀ i, 800 ≤ i → i < 816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_816 : ∀ i, 816 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_832 : ∀ i, 832 ≤ i → i < 848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_848 : ∀ i, 848 ≤ i → i < 864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_864 : ∀ i, 864 ≤ i → i < 880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_880 : ∀ i, 880 ≤ i → i < 896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_896 : ∀ i, 896 ≤ i → i < 912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_912 : ∀ i, 912 ≤ i → i < 928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_928 : ∀ i, 928 ≤ i → i < 944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_944 : ∀ i, 944 ≤ i → i < 960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_960 : ∀ i, 960 ≤ i → i < 976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_976 : ∀ i, 976 ≤ i → i < 992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_992 : ∀ i, 992 ≤ i → i < 1008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2032 : ∀ i, 2032 ≤ i → i < 2048 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2048 : ∀ i, 2048 ≤ i → i < 2064 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2048 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2064 : ∀ i, 2064 ≤ i → i < 2080 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2064 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2080 : ∀ i, 2080 ≤ i → i < 2096 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2096 : ∀ i, 2096 ≤ i → i < 2112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2096 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2112 : ∀ i, 2112 ≤ i → i < 2128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2128 : ∀ i, 2128 ≤ i → i < 2144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2144 : ∀ i, 2144 ≤ i → i < 2160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2160 : ∀ i, 2160 ≤ i → i < 2176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2176 : ∀ i, 2176 ≤ i → i < 2192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2192 : ∀ i, 2192 ≤ i → i < 2208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2208 : ∀ i, 2208 ≤ i → i < 2224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2224 : ∀ i, 2224 ≤ i → i < 2240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2240 : ∀ i, 2240 ≤ i → i < 2256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2256 : ∀ i, 2256 ≤ i → i < 2272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2272 : ∀ i, 2272 ≤ i → i < 2288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2288 : ∀ i, 2288 ≤ i → i < 2296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 2288 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2296 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560)))))) (range_split (range_split (range_split (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624)) (range_split (range_split z7_640 z7_656) (range_split z7_672 (range_split z7_688 z7_704)))) (range_split (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768)) (range_split (range_split z7_784 z7_800) (range_split z7_816 (range_split z7_832 z7_848))))) (range_split (range_split (range_split (range_split z7_864 z7_880) (range_split z7_896 z7_912)) (range_split (range_split z7_928 z7_944) (range_split z7_960 (range_split z7_976 z7_992)))) (range_split (range_split (range_split z7_1008 z7_1024) (range_split z7_1040 z7_1056)) (range_split (range_split z7_1072 z7_1088) (range_split z7_1104 (range_split z7_1120 z7_1136))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1152 z7_1168) (range_split z7_1184 z7_1200)) (range_split (range_split z7_1216 z7_1232) (range_split z7_1248 (range_split z7_1264 z7_1280)))) (range_split (range_split (range_split z7_1296 z7_1312) (range_split z7_1328 z7_1344)) (range_split (range_split z7_1360 z7_1376) (range_split z7_1392 (range_split z7_1408 z7_1424))))) (range_split (range_split (range_split (range_split z7_1440 z7_1456) (range_split z7_1472 z7_1488)) (range_split (range_split z7_1504 z7_1520) (range_split z7_1536 (range_split z7_1552 z7_1568)))) (range_split (range_split (range_split z7_1584 z7_1600) (range_split z7_1616 z7_1632)) (range_split (range_split z7_1648 z7_1664) (range_split z7_1680 (range_split z7_1696 z7_1712)))))) (range_split (range_split (range_split (range_split (range_split z7_1728 z7_1744) (range_split z7_1760 z7_1776)) (range_split (range_split z7_1792 z7_1808) (range_split z7_1824 (range_split z7_1840 z7_1856)))) (range_split (range_split (range_split z7_1872 z7_1888) (range_split z7_1904 z7_1920)) (range_split (range_split z7_1936 z7_1952) (range_split z7_1968 (range_split z7_1984 z7_2000))))) (range_split (range_split (range_split (range_split z7_2016 z7_2032) (range_split z7_2048 z7_2064)) (range_split (range_split z7_2080 z7_2096) (range_split z7_2112 (range_split z7_2128 z7_2144)))) (range_split (range_split (range_split z7_2160 z7_2176) (range_split z7_2192 z7_2208)) (range_split (range_split z7_2224 z7_2240) (range_split z7_2256 (range_split z7_2272 z7_2288))))))))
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
private theorem z8_368 : ∀ i, 368 ≤ i → i < 384 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_384 : ∀ i, 384 ≤ i → i < 400 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_400 : ∀ i, 400 ≤ i → i < 416 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_416 : ∀ i, 416 ≤ i → i < 432 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_432 : ∀ i, 432 ≤ i → i < 448 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_448 : ∀ i, 448 ≤ i → i < 464 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_464 : ∀ i, 464 ≤ i → i < 480 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_480 : ∀ i, 480 ≤ i → i < 496 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_496 : ∀ i, 496 ≤ i → i < 512 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_512 : ∀ i, 512 ≤ i → i < 528 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_528 : ∀ i, 528 ≤ i → i < 534 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 528 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 534 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 (range_split z8_240 z8_256))))) (range_split (range_split (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384))) (range_split (range_split (range_split z8_400 z8_416) (range_split z8_432 z8_448)) (range_split (range_split z8_464 z8_480) (range_split z8_496 (range_split z8_512 z8_528))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 31 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 15 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 31 → Z 9 i = true := (range_split z9_0 z9_16)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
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

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (12306306747400654607 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [13, 12]⟩, ⟨.not, [10]⟩, ⟨.or, [15, 14]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129153__k11_aux

theorem PEqualNP.Outside.V_meta_129153__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12306306747400654607 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12306306747400654607 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129153__k11_aux.upper, PEqualNP.Outside.V_meta_129153__k11_aux.lower⟩
