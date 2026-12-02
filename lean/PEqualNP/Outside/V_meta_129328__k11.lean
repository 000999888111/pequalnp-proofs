import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129328__k11_aux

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
def goal_7 : Nat := 0x6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e
def roots_7 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

def dom_22 : Nat := 0x550055
def goal_22 : Nat := 0x3c3ccccc3c3ccccc3c3ccccc3c3ccccc3c3ccccc3c3ccccc3c3ccccc3c3ccccc
def roots_22 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_41 : Nat := 0x30300000303
def goal_41 : Nat := 0xff00ff00aaaaaaaaff00ff00aaaaaaaaff00ff00aaaaaaaaff00ff00aaaaaaaa
def roots_41 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x3e3e6e6e3e3e6e6e3e3e6e6e3e3e6e6e3e3e6e6e3e3e6e6e3e3e6e6e3e3e6e6e
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0x4c4c4c4c6e6e6e6e4c4c4c4c6e6e6e6e4c4c4c4c6e6e6e6e4c4c4c4c6e6e6e6e
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xffccffcceeeeeeeeffccffcceeeeeeeeffccffcceeeeeeeeffccffcceeeeeeee
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0x5f005f00aaaaaaaa5f005f00aaaaaaaa5f005f00aaaaaaaa5f005f00aaaaaaaa
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xc0ccccc3c3ccccc0c0ccccc3c3ccccc0c0ccccc3c3ccccc0c0ccccc3c3ccccc
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xf00ff00f0f000000f00ff00f0f000000f00ff00f0f000000f00ff00f0f00000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x5f4c5f4c6e6e6e6e5f4c5f4c6e6e6e6e5f4c5f4c6e6e6e6e5f4c5f4c6e6e6e6e
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xc0c4c4c3e3e6e6e0c0c4c4c3e3e6e6e0c0c4c4c3e3e6e6e0c0c4c4c3e3e6e6e
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xf005f00fafaaaaa0f005f00fafaaaaa0f005f00fafaaaaa0f005f00fafaaaaa
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xf0cffcc3c3ccccc0f0cffcc3c3ccccc0f0cffcc3c3ccccc0f0cffcc3c3ccccc
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xf0c5f4c3e3e6e6e0f0c5f4c3e3e6e6e0f0c5f4c3e3e6e6e0f0c5f4c3e3e6e6e
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_7
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (7, 3), (4, 5), (4, 6), (7, 5), (7, 6)]
def r1sG : List Nat := [0, 0, 7, 4, 4, 7, 7]
def r2sG : List Nat := [1, 2, 3, 5, 6, 5, 6]
def mpG : Nat := 0x7f
def pool6G : List Nat := [7726763671809]
def xsM : List Nat := roots_7.map (· &&& dom_7)
def goalM : Nat := goal_7 &&& dom_7
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd4bda944842da32b1283130f0b54efe3
  | 4, 0 => 0xd4bda944
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0330fccaaa0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xa89d30d166883
  | 4, 0, 0 => 0x1513
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 8 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e1b0793264
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c290f596a8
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_7 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_7 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_7 == dom_7) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_7 goalM u ys) : RunD dom_7 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_7 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_7 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_7 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_7 roots_7 goal_7 5 := by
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

theorem low_7 : Lower dom_7 roots_7 goal_7 5 := S_7.noCircuit

namespace S_22
def pairsG : List (Nat × Nat) := [(0, 2), (4, 6), (4, 20), (22, 6), (16, 18), (16, 20), (22, 18), (22, 20)]
def r1sG : List Nat := [0, 4, 4, 22, 16, 16, 22, 22]
def r2sG : List Nat := [2, 6, 20, 6, 18, 20, 18, 20]
def mpG : Nat := 0xff
def pool6G : List Nat := [24284114321922]
def xsM : List Nat := roots_22.map (· &&& dom_22)
def goalM : Nat := goal_22 &&& dom_22
def NN : Nat → Nat
  | 2 => 3
  | 3 => 5
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xc2f2233026ae179b1042a5c1
  | 3, 0 => 0xd16e99306b989d571ebf1bc1155a570a1042a5c1
  | 4, 0 => 0x1ebf1bc1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x1400142a800005000522002214015680000440044
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0xb208882
  | 3, 0, 0 => 0x1733a41dc0e886082
  | 4, 0, 0 => 0x1703
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 23 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcef8313737c8c8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaef451a45ba45b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_22 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_22 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_22 == dom_22) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_22 goalM u ys) : RunD dom_22 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_22 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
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
  scr dom_22 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_22 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_22 roots_22 goal_22 5 := by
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

theorem low_22 : Lower dom_22 roots_22 goal_22 5 := S_22.noCircuit

namespace S_41
def pairsG : List (Nat × Nat) := [(0, 1), (33, 1), (8, 9), (8, 40), (32, 40), (33, 41)]
def r1sG : List Nat := [0, 33, 8, 8, 32, 33]
def r2sG : List Nat := [1, 1, 9, 40, 40, 41]
def mpG : Nat := 0x3f
def pool6G : List Nat := [36426171351297]
def xsM : List Nat := roots_41.map (· &&& dom_41)
def goalM : Nat := goal_41 &&& dom_41
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x80d00bcb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x30300000000c0000000c020200000202
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 42 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x32322
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x38f27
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_41 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_41 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_41 goalM u ys) : RunD dom_41 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_41 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_41 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_41 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_41 roots_41 goal_41 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_41 goal_41 := by
    have h0 : isConstB dom_41 goal_41 = false := by decide +kernel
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

end S_41

theorem low_41 : Lower dom_41 roots_41 goal_41 4 := S_41.noCircuit

namespace S_23
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (7, 3), (4, 5), (4, 6), (4, 20), (7, 5), (7, 6), (22, 6), (16, 17), (16, 18), (16, 20), (22, 18), (23, 19), (22, 20), (23, 21)]
def r1sG : List Nat := [0, 0, 7, 4, 4, 4, 7, 7, 22, 16, 16, 16, 22, 23, 22, 23]
def r2sG : List Nat := [1, 2, 3, 5, 6, 20, 5, 6, 6, 17, 18, 20, 18, 19, 20, 21]
def mpG : Nat := 0xffff
def pool6G : List Nat := [25387937628417]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 4 => 4
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe57f63d1b60e9a9c785844d017eb0134
  | 5, 0 => 0xbe8db99aa7c90e059b50d43d9907ccfb8a1670c0155da402
  | 6, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000fcc00cc3300330f000fff0000fc00fcc000c0aa00aa
  | 0, 1 => 0xf000f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x78604760443054432104
  | 5, 0, 0 => 0x328605038054386055386045036044386105
  | 6, 0, 0 => 0x38604
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff03f1c40e3b0e03ff00f1fcf1c4a0c4
  | 0, 1 => 0xf1fc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe273596ca693607fe20fdfe0190a24d
  | 0, 1 => 0xc9f8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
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
  | 4 => 11
  | 5 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf81f9d6bb98739f5ac2a2d7e76e506367638776c5885da274d86f3bc319304d22fd4567715d23ab013e0678d
  | 5, 0 => 0xfe4b2921e75ece4ed0b7ba92c2772336bf0ce86eb98739f5b9049c2f89d416e187f6a35c6de027f76874ab80643321505f451fac521f5dd5435130c2279066a01475c3a9
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x84101000010610006101021000a101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xf585a408
  | 5, 0 => 0x6d34da69a4d36
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_22 roots_22 5 s ws hint
  | 1 => checkCutEntry dom_7 roots_7 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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

namespace S_39
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (33, 1), (7, 3), (4, 5), (4, 6), (7, 5), (37, 5), (7, 6), (32, 34), (33, 35), (39, 35), (36, 38), (39, 38)]
def r1sG : List Nat := [0, 0, 33, 7, 4, 4, 7, 37, 7, 32, 33, 39, 36, 39]
def r2sG : List Nat := [1, 2, 1, 3, 5, 6, 5, 5, 6, 34, 35, 35, 38, 38]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [43049111585025]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 3 => 3
  | 4 => 34
  | 5 => 15
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb8add64586cddfa956a246eb
  | 4, 0 => 0xfb15505ef8f122a0f6c07d10f027716eeb0a78f0ea1d2f46e90d1534e7213d63e232a2f9e1c9923ddd5e5df2dd571114db6b3943cb872bd7c5a79aa8bc2b591ab80bf94cb0fcbe199c4232de90f38a4c80d1255b7cde2aef6d592d15586896514fbc77114dbe7fce4616133b2ffd691d2bf217322ad762872a11f63419077d4a0d51792a0890624d
  | 5, 0 => 0xe8dbe48cc694e452c4a547d2ba6e77ceb8e17c76b6f5a4a5a7119739a25e47989b5b931992bf07eb8fe2317a8ac538fc661cc8033bfcf2ea195b4b5b
  | 6, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ccaa000000aaff00000055a0000000a03300000033ff00000000cc000000cca2000000a2
  | 0, 1 => 0xff000000c0f0000000f0ee000000ee8800000088e0000000e05f0000005fc0000000c05500000055
  | 0, 2 => 0xf0000000ff5000000f5aa00000088ff00000088f3000000f3fc000000fc0c0000000c8000000080
  | 0, 3 => 0x3f0000003ffa000000fa00000000330a0000000af0000000c0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x5090c401988203
  | 4, 0, 0 => 0x134244a3826414c2642b82841492642b8264104d14104d047b8264139ac412c264385264104ca4124c34105284384c44
  | 4, 0, 1 => 0x11883416c2441048841582843b8c34118774704da4104d943e02643b8284105174139034158264704d5478526414cc34
  | 4, 0, 2 => 0x104dc4384d74
  | 5, 0, 0 => 0x41499002098882705265149c13280ee09900209ae80138c341382622804e0a104e09aea2db8265138264289c130d44e684ca2704cc5
  | 6, 0, 0 => 0x138264
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff32dccfade9c85adfe84a522dcc
  | 0, 1 => 0xff339f8b732948a721637a521233
  | 0, 2 => 0x181fbfbb733fccffff9f80002948
  | 0, 3 => 0x16b7f7f003310139c8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfca8cddfc880d00357e00fca80d5
  | 0, 1 => 0xfc831f0fffcc08c7c3f2fc483322
  | 0, 2 => 0x383f3f23023e08c7d7ffa3828000
  | 0, 3 => 0xedff7f40d53037120
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 29 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 29 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 29 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 29 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 16
  | 5 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe374492dd3f2299cc12d48f3b18e0946b08d0e06a3c690dea1a9fbda95f3f7ba8e460dcc8bab65a87ea6ce1f76e5fe7b6ec2c0b3630cbc934504d59a2ffabb1e
  | 5, 0 => 0xa7717904a58940fe76e5fe7b717e631c708f56695e2627a43e9727f5385d57c42b6625b42b3eec7d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x84100801000a100061000210000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xaa3a11918440
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_7 roots_7 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 34 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 34 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 15 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 0 = true)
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_39 goal_39 := by
    have h0 : isConstB dom_39 goal_39 = false := by decide +kernel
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

end S_39

theorem low_39 : Lower dom_39 roots_39 goal_39 7 := S_39.noCircuit

theorem low_43 : Lower dom_43 roots_43 goal_43 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c00000c0c, 0, 2)] (by decide +kernel) (by decide +kernel) low_41

namespace S_45
def pairsG : List (Nat × Nat) := [(0, 1), (33, 1), (4, 5), (37, 5), (8, 9), (8, 40), (12, 13), (12, 44), (45, 13), (32, 40), (33, 41), (36, 44), (45, 41), (45, 44)]
def r1sG : List Nat := [0, 33, 4, 37, 8, 8, 12, 12, 45, 32, 33, 36, 45, 45]
def r2sG : List Nat := [1, 1, 5, 5, 9, 40, 13, 44, 13, 40, 41, 44, 41, 44]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [49672051818753]
def xsM : List Nat := roots_45.map (· &&& dom_45)
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 3 => 3
  | 4 => 47
  | 5 => 21
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe23ebd63d15ba7d55e1fd701
  | 4, 0 => 0xff1d27f0fbaae5a5fb545d4de179f096df65bd7dcbbc2f2aab0508a0a957564ca69388dd987440be977cfcbb96742cca95b0734f907deadf8bd349dd86e53fdb8325b32f81bc4b2e80b37b3d7fefc1c278a0c4e576b2a7c96fd065af6a9ddd3f69da23c46105323b604178c05d674b9b5d45a58f5c81ec144ff6ac534dd77ead43fba32d43b2aaef3816cd2032cf95612c7745952a169eb32952e5382733b79222012f221c57e9821bc82dc61868841e17fe20a214a8f77208a80270
  | 5, 0 => 0xddb0cf78b77acba7b229b2e9a8aa46bba69388dd9877aea990d2d7508c23bb3080b37b3d8009a0d87fefc1c27abd395271248e4e6f5bcf956d6501a26be951bd5044673d47453ff33a35fac63816cd20376cf2bb
  | 6, 0 => 0x90d2d750
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c00000c0c003300003333cc000000cc020200000222200000000cccf3330000000088880000888a03300002033
  | 0, 1 => 0xc0c0000000030330000303300cc000000cf3000000300080800000808330000002200cc000000000030300000303
  | 0, 2 => 0xc4c40000c4c430000000300cccc0000888a2220000000044440000444733300003300cc000000cccf00000003000
  | 0, 3 => 0xcc8800000000202000002020c0c000000030000000000000cc0000000303000003333cc880000cc8a20000002200
  | 0, 4 => 0x323200003232cccc0000c0c333000003330
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x214431440cc20403
  | 4, 0, 0 => 0x891d344891c140911c140891c144470434085381409004d4150043424704340893c1408e04d408c1c1408904b408a1c1408904840870464
  | 4, 0, 1 => 0x852d340854c840855c1408704d41470434085056454214b41c1343408f04d414f04340812cd41412c345451d4408120d414120340854134
  | 4, 0, 2 => 0x24705447c51c1408505e4089401408505d4089701408705b408568140851d3415a04340855d340874cd41474c340853d340991d84
  | 5, 0, 0 => 0x54214705400851c14482147054008704d40851c13540147043400214f050008504b40851c10d40085048409914705428051c150851c15140085401400224705021491c15
  | 5, 0, 1 => 0x21621c15842147054214705850851c14d400851d34
  | 6, 0, 0 => 0x851c14
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 46 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe730effc7c310803d7f0ad42bf0f
  | 0, 1 => 0xe423fcf383f1c0c423100c400633
  | 0, 2 => 0xeff4030fc2b50a2bd7ffac7d71c0
  | 0, 3 => 0xd428402180b100382b9fdd7eb100
  | 0, 4 => 0x3dceff3b9fc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa73015fffc015f057fea0557c14f
  | 0, 1 => 0xa2029cf003ffe00533ff0fa81633
  | 0, 2 => 0xafb1630fffd400aa83ff0fffe9c0
  | 0, 3 => 0xfa81413588288000029dffffd550
  | 0, 4 => 0x3ddfffb3ffc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 35 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 35 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 35 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 35 then wireAt i else 0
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
  | 4 => 18
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfa516518dee2532fc9bfe1f8bbebc898b619c79db1f91fd6aca3751f90f4249c90d2d7508a3df26288bbb1077abd395271248e4e6d6501a2561e0fef3a35fac62478395a0ea61bad
  | 5, 0 => 0xda2fe0ca1ab71f56111e74520d5ee7a6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_41 roots_41 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_45 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_45 goalM u ys) : RunD dom_45 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_45 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 47 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 47 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 21 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 21 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_45 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_45 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_45 roots_45 goal_45 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_45 goal_45 := by
    have h0 : isConstB dom_45 goal_45 = false := by decide +kernel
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

end S_45

theorem low_45 : Lower dom_45 roots_45 goal_45 7 := S_45.noCircuit

theorem low_54 : Lower dom_54 roots_54 goal_54 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x55005500000000, 20, 52)] (by decide +kernel) (by decide +kernel) low_22

namespace S_60
def pairsG : List (Nat × Nat) := [(4, 20), (8, 40), (12, 28), (12, 44), (16, 20), (52, 20), (24, 28), (24, 56), (60, 28), (32, 40), (36, 44), (60, 44), (48, 56), (60, 56)]
def r1sG : List Nat := [4, 8, 12, 12, 16, 52, 24, 24, 60, 32, 36, 60, 48, 60]
def r2sG : List Nat := [20, 40, 28, 44, 20, 20, 28, 56, 28, 40, 44, 44, 56, 56]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [66229403653140]
def xsM : List Nat := roots_60.map (· &&& dom_60)
def goalM : Nat := goal_60 &&& dom_60
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 7
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xa12d5ce2
  | 3, 0 => 0xff1f25c3ecf566487edfab0457ed3edb1c4953a10c7f4cda
  | 4, 0 => 0x872987d5729331ec5b2e585d57ed3edb27253feb19c518d4079b5959
  | 5, 0 => 0x729331ec
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x88008800000000044404400444044022222222000000001011111010111118800880088008800000000044444446220220000000001010000010100000
  | 0, 1 => 0x88880000888c444000044440002020202020202020011001100110011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x508357035603530353433023
  | 4, 0, 0 => 0x539b45a3945a30405303a39245a9845a794
  | 5, 0, 0 => 0x5a394
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 61 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa4029eefc816dfa7380dfa482920
  | 0, 1 => 0x183f9f0b4b5631
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa2bffffa2be8aff38175fa28175
  | 0, 1 => 0x382b1f535f4031
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_60 == dom_60) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_60 goalM u ys) : RunD dom_60 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_60 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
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
  scr dom_60 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_60 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_60 roots_60 goal_60 6 := by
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

theorem low_60 : Lower dom_60 roots_60 goal_60 6 := S_60.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (33, 1), (7, 3), (4, 5), (4, 6), (7, 5), (37, 5), (7, 6), (8, 9), (8, 10), (8, 40), (15, 11), (12, 13), (12, 14), (12, 44), (15, 13), (45, 13), (15, 14), (32, 34), (32, 40), (33, 35), (33, 41), (39, 35), (36, 38), (36, 44), (39, 38), (45, 41), (47, 43), (45, 44), (47, 46)]
def r1sG : List Nat := [0, 0, 33, 7, 4, 4, 7, 37, 7, 8, 8, 8, 15, 12, 12, 12, 15, 45, 15, 32, 32, 33, 33, 39, 36, 36, 39, 45, 47, 45, 47]
def r2sG : List Nat := [1, 2, 1, 3, 5, 6, 5, 5, 6, 9, 10, 40, 11, 13, 14, 44, 13, 13, 14, 34, 40, 35, 41, 35, 38, 44, 38, 41, 43, 44, 46]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [51879698563329]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 1
  | 5 => 32
  | 6 => 48
  | 7 => 10
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xcc49f1a8
  | 5, 0 => 0xf3b8b91ff323bfb6eea3818feb8d48c3e48a8095cdbdb488c85013f4c807c373c70988d5bdf12f0bbafd2097b371c3aaa8446f499bed8c9291d6f82a907949298e1c96f07425c2f7683a5af2645f12486336546e63009aad628879105c0f6e164cd49bbc4bfc22cd47b6044a371896cc2cc0eefc065899fd00a6b81b008bdde1
  | 6, 0 => 0xff34a24cfdcf4d87fb1f86a4fae0e8cef3b8b91fdcbcbfbbd628af5acf99e309ce74a57dc8a5e75ac640d33dbfeb6912bdf12f0bb56b9880b4931f91aa0e7879a568b28ba3ae23709fb6d0a999f2ef8598fa57c198cbe0798932a25c7fa40e6c7df175d9794e7baa6eef96c16ce020e0683a5af2680be3aa643bcb1262887910626ee82d54ddcc1a406189c53c202411374878f83654b14c3602a4dc337bce433321440530e710b82f9f757d2ba0e59d28eb49ca246b0ba323941d5b0333322c
  | 7, 0 => 0xdb303c9fd975ad84d0d157b6cec1e1d59e01e506983672416bca2ef00bf0396e058fe46505616d1d
  | 8, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfffff0f00000f0f0aaaa0000aaaa005f0000005fffff00000000ff000000ff00cccc0000cccca5a50000a5a5
  | 0, 1 => 0xf5f50000f5f5ffff00005555050500000505ff000000ff550f0f00000f0fa0a00000a0a05555000055550a0a00000a0a
  | 0, 2 => 0xfafa0000fafa000000005555f0f00000f5f5ff000000ff0fffff0000fafaffa00000ffa0ffff0000aaaa5f5f00005f5f
  | 0, 3 => 0xaaaa0000a0a0000000000f0fffff0000f0f0ffff0000a0a0f0f00000a0a05050000050500f0f00000a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0x88e4152cc620a94620a92b2304a75184aa22c4620c14620950a278527570c41528c4153546c304aa20a56751882942882a49d4412a0ea3304a45
  | 5, 0, 1 => 0x189e12a8e41525462d052a313c39518825c28ae151d4627854a3106095904aa3a8c4f0a54620aaca31542551d0c12a882581d44f094ea3918295
  | 6, 0, 0 => 0x18ae60a5a2316825688c460a9802095475d8c46095857304a7688c460a5862095496188255a186279825600c570a9462b84ab600e412a9403168255188c12d98111882a5
  | 6, 0, 1 => 0x188c1525802305275188c12a1b63104aa600c414ad783104ab6189e12a59c3118296188c12f58460954761182549d80209567500c41525783104aa6188254ad803104a85
  | 6, 0, 2 => 0x88c412ad803104b05189e60a5862b84aa600c4f095663118256188c14adb8311829688c412a986230539600e46095462304be600c4f0a55c3118256188c12b5846095676
  | 7, 0, 0 => 0x188c12a9802304a75188c12a5803104ab500c412a9462b9825688c46095862304ab600c460a5783118256
  | 8, 0, 0 => 0x3118255
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | 8 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xbfef7fe1fc7e3e7388e603780037fff40109e01ff802a4288a47c9f1fcb
  | 0, 1 => 0xff3ffff7ffebbadc00c0701f807fe3300f01c0ff21c472018c771980600004
  | 0, 2 => 0xffcfe3f80003b8cffc3fffdf807fe03ffffe3f9f21fff23fff88e60378ee37
  | 0, 3 => 0x1f39c47300000701fffff1fcfffe2399fe1c4720180701800780004
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xeefff9c1f87c0c71996e85a8012ffff11001e95ff802ad62a95001b2cd2
  | 0, 1 => 0xce3fdbe5fff3348800c06017a57ff2231f03c1e000c834338e669118e0120d
  | 0, 2 => 0xffcfe7fa0011148b383f2f97a57fe0ffffff7fbe95ffb43ffddd6efffcdf2f
  | 0, 3 => 0x638c83400000b07ffffe9f0fff751a19c0e8343382609018f81a0d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 31 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 31 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 31 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 31 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 120
  | 6 => 199
  | 7 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x44d4ce32
  | 5, 0 => 0x8c322c8f8c0fe4ea8b9a07e18af2fe8988b8b24b85d467c0856cd4b5843ed2d6835002927fbe94af7ca7534a7888607b77a440e273109a247026a4b66972790367d2b180668feb9064f23adc609723715e86bb385c7fa4045bb40a9f5b5b81b659ab46995922d69354cc0551527957654f0c422b4f06653049b63bc4465417d64566e80943ba61653e567cc03d9c2bd43ba04c273b576e793a23a83f371fd3e53712b4b136bd335534bfc39a343fe858310161f92f5055152aa92f3228eb49ca246b0ba3240c088221945c491e4668611944b81711f3255f10752dd70f8615460e187b9e0ae04f5806c8027605fd3686058fe465052e6d760333322c004b54a4
  | 5, 1 => 0xffd7ecf4fe785e44fdcf4d87f9d52d77f4e1a51ef44de0cdf369625fe5fa791fe43552a9dec61877ddb8521adb2522cfdb13722cda9e9983d9a72b47d98186fad975ad84d24569e3cfeacdd4cec1e1d5cd625111c7110009c38de3fec2894aaec22de737bddc021cbda1d84bbd7bdb4eba88da41b6d93705b523cdf2ad6bcaf6ad675019aa652600a8e72e78a8c18a2ba5d92692a3d096f3a3afc626a3a45cbea30fa849a1517137a0f60dc0a07541ed9fbc9ef99f2ad1059e01e5069c7df18b9b92291b9abb05869978ef2396ed3c66965ead85917b94b38ffa53ce8f6cddfe
  | 6, 0 => 0x4970cc8e47baaf73463cb7eb4617139e45e89c5645dc8d8144dfc19e43aa6ef042e0af8140a7d96c3f84ea353c805a783c51e3303bc4c09a3b576e793b28c1d23afda5203adc66a73752c90a3683c5ab3645a90036255c0235f94dd532acd744315a125c2e016b932d532f8b2c24e0c22a156ae121c360111f7033c91f5500e11cb071271bb76bd819fcdcbd18baf7fa14bc681a137fdc2e12a2c9fe125502071220b2b2117b9b0a115886ef106623970ffda3820f49110e0e7023560d8a78630bf0396e0a68c50309e86dfb09bd6021098d0a84097b227807c1cdc906a6168f0641460f0628cfec05b257e80585ac3105427a1e053fdb7b0514ee4f0352024a
  | 6, 1 => 0x9f1817309eb346b09db35b619da81bad98f2bb2898c5d9dc96ac9161958f6af29001bed48f6d2d8d8f1154ce8db76d598aafbc5e8a37eba789bd03a786e3004085a5f078855cdd6b80538a1c7ffebd7f7f841ff87f3856a27dd631057cb1d1a97c3a39737c1ba1ea7a2ae74278f3183377a410a97788e39176af7862759fbe6d73774c1c71f6c4627167d63b6e9aaffb6e94334a6d13ab906ccdcd166c84bd696a6fe817697534116832be596743c27a66e558d16619a1636199633c60e5074d60e36d7160b4f629604338f95ec168625e850c2e5ac8c95f5916ad9955e94f9355d9e04750ae33c75014fdb04ff25d8b4ec423294c7768a74bf1d4da4b8a6aaa
  | 6, 2 => 0xf3adac55f389fb4df34f8eabf2ac3561ee03d179ed5a32ebec8120f5eaf55d81e4de95fbe3fc6b4be35cd0e7e1e2cd2fdf321008df16e2f0dee4b000de89143fde5a4849dd60eb97da270f2ed8bda17ad7c2ee4fd70574bbd4f25b19d4683e24d2ad1fe8d0d157b6cfd813ffcfc0bdb8cf73437fcf26e854cef53eedc9cc12fdc71db7fcc6174aa0c16191f5bfd1519dbdcaf761bb9bf1d4ba3560b2ba05fa9ab98a0a69b942854cb88456d4b83c4765b6522288b37fd439b2fcac0fae962dd4ac6dc0fdac515e29a9b31502a892be35a8640d78a848e060a835d8cba8076183a3e855aea3a686d7a37fac28a352bff9a32448b1a2baa503a1ed23199fa9b175
  | 6, 3 => 0xfe6d716efd811e5cfa8c0fccfa4cf9fdf9556e12f69f542df5a92930
  | 7, 0 => 0xec19ac9ce9475e4de2354b11ddfd62dfd91a4a0dd37ae575cb56f506bcaa8a54a7be4e76a2db35a496aaf7858151f4be7f3856a27bde9db27247e48c67219c70578aea253f42ac8c3c6da0a33c08d0233b576e792c66de4114f99a1c14de6d04058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x3240220000100022010034402200000000a1030010440201002440220000410c1201000180e201003240a2000000000000000080e200000488020000000000010030440201000080a2000004840201000008010000420c12000000000002001000e2010032480200001440220100000021030030402200000280e200003048020000244402010020002200000080e2010000080103000400a200d120002300
  | 1 => 0xc9100000000a100000008110000000c51010000040101000000210000000c110000000021010000006101000000e101000000e10000000c1101000004110100000000030034480200002000e200003040a2000000806201002048020000000081030004006201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x35241445348d09140a3ce28534c14b2892071841440c1081
  | 5, 1 => 0x25c0db35f78559931074c6c571b65a482699350605297595
  | 5, 2 => 0x3a076134c15d60219e19834580219425e31251b80d69a34d
  | 5, 3 => 0x34a3672a35a60e525c0839236228d888e7a1
  | 6, 0 => 0xc30af0b2772bc2ab6b5acbafb0f9edbadb6db53b0faeaa68
  | 6, 1 => 0x2675adc6a3e7b0f4edc4f4f3372370cf0c93bf0c6db2dacf
  | 6, 2 => 0xbefccdbef373ceb3ecb0d349b71b2c9ea5b04cdccdc2c3ed
  | 6, 3 => 0xc30b4dce79ed3d635c36bcafd16a93b2b3f35aa9cf0b0bb3
  | 6, 4 => 0xa6cacd9d6c30ba7c2db6faf3be9cef72cbf436a9efd29c27
  | 6, 5 => 0xb284cfb4dcecd3034226d3f05abae8bf3c27b2db2fb28a8f
  | 6, 6 => 0xd9f39f026b
  | 7, 0 => 0x135965964d35965934e74d35934d34d39e74d6
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_39 roots_39 7 s ws hint
  | 1 => checkCutEntry dom_45 roots_45 7 s ws hint
  | 2 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 3 => checkCutEntry dom_7 roots_7 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5 : ∀ i, 0 ≤ i → i < 32 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 48 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 10 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 0 = true)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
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

end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 9 := S_47.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (33, 1), (7, 3), (4, 5), (4, 6), (4, 20), (7, 5), (37, 5), (7, 6), (22, 6), (16, 17), (16, 18), (16, 20), (49, 17), (22, 18), (23, 19), (22, 20), (52, 20), (23, 21), (53, 21), (32, 34), (33, 35), (39, 35), (36, 38), (39, 38), (54, 38), (48, 50), (49, 51), (54, 50), (55, 51)]
def r1sG : List Nat := [0, 0, 33, 7, 4, 4, 4, 7, 37, 7, 22, 16, 16, 16, 49, 22, 23, 22, 52, 23, 53, 32, 33, 39, 36, 39, 54, 48, 49, 54, 55]
def r2sG : List Nat := [1, 2, 1, 3, 5, 6, 20, 5, 5, 6, 6, 17, 18, 20, 17, 18, 19, 20, 20, 21, 21, 34, 35, 35, 38, 38, 38, 50, 51, 50, 51]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [60710285541633]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 3 => 1
  | 4 => 28
  | 5 => 99
  | 6 => 78
  | 7 => 11
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2e3d9253
  | 4, 0 => 0xfc44a81ff4264efbdb04e578ca8a58aac8a71018bec4b40bb86bfd25a93b1713a36a6636a0ee18a895a85021918b429e7b7d34137b0e3c11797442f76cef3fb26710b858525a84fe429ebf153d8b839d3d4df39f2fb1dbb02f8bdd8a23a31383214072ef1887238a0f5789aa0a06be34
  | 5, 0 => 0xaa0d13c0a9ca415da3a7f634a26262059e572abe9cc682489bd98b619828e9d897e4acd5942ffa6993f0f94493e2c119909514a98f13c2a48e91f5a38b37a9df82080fff815f4ced80cfdf8e7eff06bd7eeeacd87d39118a7cb744897b26855a77f4e0506ef52e746d2455a3649d776a5fdd56375d9b820a53f0547b50d504304e02a51d4db56bcd485596ea41c21e983d8b839d3b57966d38d1b1713873aed8367ae5d033dede7b33115d7a322b6e2731753a602c912aec23adebb721e4b2b41f9e5d151f0baef91e2da31e1c4bc602169cb98c161aec8b114bee1610c7cbe30a444e320858d67604bed66e043bc8f3041f2e1003d5085d0389d80102ff7167
  | 5, 1 => 0xfe011f6cfa7f1917f8b053f6f4dda7b6f17917cbf141aa86ee2dba68eaee3de1e59b5ebbdf9fc607dd1781b4db25c69ad9c13eadd9246e5ed732f5bdd6660febd5ce6f3ecfde8dd2cdde0878ccc23eccca8dc25cca7f0ac2c50b0b53c437da08c406fc3bbccbac47bae96a48b4a12997b273f53db25ae549b0d41b38b08046f5b02750f7af06e65caec93fd6
  | 6, 0 => 0xa90bb25ea6bd2373a3e41fb8a3b891b69e94babc9b752a4b9b499c49965e720c9495390992096e9e91bc354e8f1cbef18ecf85a18dfb50e08cbfbcab8bf2a15087e8588e8544b8f7811e803b7fb17ead7cf4d4877cd87af279ebcb4572908bda6d263ee76be2a74c68111a2b64299e2062ca05e459a8b12d588846924f577b8149074e7a479e5ac5459eca233d7cca673d2f91173aa3c6ac355327d82e461a5b2b6d16a0288066f3284bd6bb26e1bf1725247b922182bb7620430dda1e286fb216a5b5d916587c891599063013c0a56111897e141107b11310710c500fa80a5c0e50dca60a5e13fe03459afe0211824901e5f44701c448f90176ab710174c22d
  | 6, 1 => 0xff6fe744ff3c613efa846335f8ede3f4f19f332dece08e9de25311a7df4f67d6d6e07269d6128b22cacb525aca141635c7af0354b14e5d99
  | 7, 0 => 0xfc6186b5d1cd36f1aaf62263a3f876e69661eed3963660d12932dee32659db28236d2b7b11927a6111454111
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00cc00ccaa00aa00aa00aaff00ff00000000ee00ee00ee00ee33003300330033ff00ff00050005f000a000f000a0cc00cc00cc00cc
  | 0, 1 => 0xcc008800cc00880000000033003311001100110011fa00fa00fa00fa0f005f000f005fff00ff00c00080ff00ff00ee00ee05000500050005
  | 0, 2 => 0xf000f000f000f0ff00aa00cc0088fe00fe00fe00fefc00ec00fc00ecc0008000c00080ff000000ff00003c003c003c003cea00ea00ea00ea
  | 0, 3 => 0xff00af00ff00af000000003f003fc300c300c300c3ff00ff00c000c0ff00ff00000055ff00ff00cc0088fe00ee00fe00eeff00aa00ff00aa
  | 0, 4 => 0xff000f00ff000f0f000f000f000ff000f500f000f555005500550055f000e000f000e0ff00ee00ff00eefc00fc00fc00fcc000c000c000c0
  | 0, 5 => 0x3f003f003f003f03000300030003ff000300ff0003ff00ff000c000c0f000a000f000aae00ae00ae00ae00005500000055ff000c00ff000c
  | 0, 6 => 0xff00ff00fc00fcf000f000c000c000005000000050ff000500ff0005cf00cf00cf00cf0c000c000c000ca200a200a200a2fc00a800fc00a8
  | 0, 7 => 0xbb00bb00bb00bbc800c800c800c8af00af00af00afff00fa00ff00faf300f300f300f330003000300030ff00ff00c800c8fa00fa00c800c8
  | 0, 8 => 0xe000e000e000e0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x80803
  | 4, 0, 0 => 0xa5408040a5098640a4831140a0480040a0420f4020030e40e0030b40a0030b40a1000b40a0400d40a3000b414040064121c08040a0400840e0430340a042034
  | 4, 0, 1 => 0xa3008340a48e864380400640e50086436040064340400640a6408040a1818b40e0420040460b8040e3008042c040064
  | 5, 0, 0 => 0xa612800ca140804019429242812285308c00650e5c0800ca1cc1708014297021002853030020500140860681cc0c2e0142a22e3c32982c5c006538490a00ca14f970019428c2e0402922e0031e5
  | 5, 0, 1 => 0x3848b8606a70c17001942800c994a854e181a6500140061686cc1700194e122e012285240152650a5c30352a089170019429842803285500032653460b800ca15380489942a20200328502003035
  | 5, 0, 2 => 0xe60b8606a14f800c99429818013287240122650a0400f0ca14b810c0d42982e101a85248032e50ab4b800ca14c0c2e0d43922e901a853004303538480064ca1d3970019561200193285300032b5
  | 5, 0, 3 => 0xa4998664a14917620d400702003205305c00d50014084008158170019429242197a85020030b50a6000616a1c90606994487305c0287300032650014601008140800c99429808013285305c0085
  | 5, 0, 4 => 0xe490a00ca14b8400a542a1020032982e0030e50a9cb8606adc9360019428c2e014a85245c02a50aa0b800ca140800ca542970019aa85685c00650a5c00616a48b80483942a72e01228502009865
  | 5, 0, 5 => 0x365c00652a15e01001942927619d2853054b8050a6060100a14924069942982e400285280400650e9c0064ca14c17083d42a500194a92001930e55848b800cae49170019439700194a92705c0065
  | 5, 0, 6 => 0x1cc01001942980c0d328530042005
  | 6, 0, 0 => 0x1c9170c0d4007305c00656e1c91700198292180032660014b8100194005305c20050a48b800cc982922e1030360a48b807c1982922e01e8660014c0c2e0142922e181a660a486170c0d82982e0032660a48b800ce98007245c0245
  | 6, 0, 1 => 0xa9cb800c998292660032660a48b807e198292425c30360a6109700198292425d00660a48b800c3583922e0030360e48b8040198007240032650a4909700918487245c00660a60b800ca58292080032660a49d97001982922e003086
  | 6, 0, 2 => 0xa4803d0c9982922e0032e60a48a97001982922e0120360014c170c0d42922e0102460014900489942922e4000660a48b8606e982982e0400660014917480d42bc305c00663848b80401980122e0030e500153970019429242003266
  | 6, 0, 3 => 0xe48b840019829200181a660a480200c998292180100660000281001903922e0032660e48617001982a2305c00660a60b800c0d82922e8030360a60b804019800524181a650014c000c994292001933260e48b800c398292765c3036
  | 6, 0, 4 => 0xe48bb6001982922f0000660a48b800cbd8005300400650a60b801e1982922e012266007091700194292420100660e49097001980054e0032650014b800ca542922ecc00660014921401942922efc3036
  | 7, 0, 0 => 0x5245c02450a4909700198007245c00650a48b84001982922e0032660a48617001982922e0030360a48b80401980052400326500149170c0d4005305c0065
  | 8, 0, 0 => 0x5245c0065
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffff8f194b650e33ffa208276dbc78c32e8f2efffd1e41f34fc3c4668b8688
  | 0, 1 => 0xcd170d100000e1cc4921c39f7dfc7fc32c0f0efffff1e33fffe3c608203803
  | 0, 2 => 0xcf3f0ff1fb7f1e33befe3fe669f8788cd170d11f07ff00008a00b876dbc78c
  | 0, 3 => 0xfdffff1e0000e1cff75ff47ffffc78cffe882efffff1e33b6fe3c67edfff8c
  | 0, 4 => 0xf8fff80e6181e01f3dfc3fdad26bc73cd3f0f11fb7ffe333cfc3fc668b8688
  | 0, 5 => 0x32e8f2ee6181e01fe3ffe03fff441043080f0094b650e300900039fc1ffc00
  | 0, 6 => 0xffff8ff99e7e1e2008000387c3ffc03fdd7fd1e0000000296ca1c6669f8788
  | 0, 7 => 0xb7faf7ff9a2e1a22d7cbdc7ffdffffcfffffffe045005c3fffe3c677dfc78c
  | 0, 8 => 0x669b8788
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc32c5543652677ff000007ff9dfbf003cd3abff82400800f10e87fe1962a
  | 0, 1 => 0xf18320100079a754003102057df6ffdffc3bc5fff800003ffcefdfa8209002
  | 0, 2 => 0xe3c4fe1e3064023fffffffffffb7fa00000001e07fe103c7fd8ed57d94fbd
  | 0, 3 => 0xf1fff3be007fe77c3802712ffe00620ffc00c45ff864023ffffffff8dff9dd
  | 0, 4 => 0xf1fff09fe387603c39f13f92f26b6620e3c4fe1fffffffffffdbfd07000620
  | 0, 5 => 0xf1fff3be00012017c0ffc22ffe1900af183b01be3e7667c390031178fff84a
  | 0, 6 => 0xffff6ff41c0018803800310783ff842ffc3bc5fe386402800c24caf8dfb1d8
  | 0, 7 => 0xa1bed3bb5f0418a3c7ceccfffdffffd0e3cdfea00788743ff0831457c10628
  | 0, 8 => 0x71807b0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 65 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 65 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 65 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 65 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 38
  | 5 => 161
  | 6 => 184
  | 7 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfa2695fee3cc3959cd70f02bc7f28a0ac5d75bdfc1dc6970bf609ea0bddb7532b91239bbb152340caa8fa88ca83d0cd89e94babc9a29bac096625bbe940a2367936b152d90ac88208c1969357e0afea160c2edfc5d6552b55a27c8694f7bcccf4f44a378478ed612416131243960bf4c3834f92d2fc603c02e3c974c207a8137202c45c11ee4ac511c2d3777176ea6a3126a2fac125b6b2b
  | 5, 0 => 0x5ab0bee858da5b925888469257e7a625567cbfae560d3c2e5426b3f1518777d74fbf5f9d4f6c83be4e6da5c54e3e45aa4ca06d5d4c0ee8774aafcc9e49841e5748447cd3451f143f424c02d73e1aade73d1263b33b692ddb39fd607639207ca53887e2343786fb61348cefc52e8ced382e7a274a2c327dcf2bc2c0102ab2c8482905e84125b374f223a427d82394621d236d2b7b2149f224210875092069d5bf1fb5d19e1eb4f22f1dec56dd1d447f851b06422e19dc4b1a199d117217b9423b125b6b2b11927a61114541111136737f10f1d9f410ae8b2410a4a0a4103fbfaf0f1f77360ddb20840cda41150c8ccfdc061b9b8202d6e97800354e730001c86d
  | 5, 1 => 0xcd25880eccd84ebecc38d61ec55844a3c346c10dc2e0af36c22c5324bd370b4dba5e2504b7f49462b411b779afadbdf3ac1145a1aaf62263a73ec886a5f077dea5e2e6eba16eeaa2a0ed1da19f205b759caa4ab79c3a917a9a3c80ae9727560295bb889d9415c6c4935e9917932b078c92dccc1692ced5cd92b57b1f919532a68ee834a28eddbdcc8eac74cf8cb8087f8a5fe06088d3508285502e83851ab601850bf18083e0d7837f9a6b5c7ee4d3187d9de2217cec9b947ac2fef77abafe3f752eecb47335e43e720567326eafe3d76cd71c536cb4946368081dde66d35646664785ae64aa8297638f6d136175f4985fc4b3415fc322925c7df7505b56c96d
  | 5, 2 => 0xfec9ef8afc6186b5fbd489edfbc0e648fb49ca64fa97f238f75bdc30f5135a86f4e43a9bf3667a7ff1b5bf3ff06dccabf008df38eda5f5cce9e6352ee79e3ee7e69868f6e5812b16e54e256be1f08a24df003928dbcb44b2dbafaad9da5d6195d8a1bf30d718c218d6128b22d4f725afd3cdd285d3737451d1abc63ad015d90acd62dbb4
  | 6, 0 => 0x5948ef4b568436f956438df5551d18f75496adee53a251f44f3d47dc4eae918e49a9e39047cf14f8477f15a44587617844a985df445c4c8f441b94133f020b743d22f5d73c7becc639f23b4437f33d3e37b848e42f7892332b4844bd2b02e9f02afc17e62aa13bac2932dee32866334e271f425726f831bc25dd97ca25cd91e92485f87921ce839f216887d11eb04cea19b9edac183709d61831440d180b7bd417b2a16d175d026016175111161611691570480013e822e713d1ffbe13a671bc10aca41e10a4e7011085cab81056e1ad0f5ad10c0da71bfc0a1c195a09fa3b3c09f08b580728131f066ea6de054f4b9b03f2196303bcd46d02524f200198baf7
  | 6, 1 => 0xa82ef62ba6a2efcea5e2e6eba542467ea3c9ec13a22b8d0ea2103d09a12aad9fa0dd3c669ced096a9adf2fac9a1405af990c6155972756029661eed393679564931a5c14927f06f491225c208fd40b788f79c49e8f028b4c8cef5f288c5f2bff861e2514854ca4e880acfaac7fbd10297e36a1b87df95a5e7dc654b37cb261947a847ae579d197a0783eeb3e75a9ceb274e14ff7744373fa7334bded704b57ba701bb13c6edab9be6ed249926e8510426e01e2966de3f2776ddf7d246cf22bba6beba3996b70d9b56b454bb368c866b267c3e0db66643a24661700d46466459463069edd62b9658d6175f49860769a715f12804e5d0008a459a155e65996289b
  | 6, 2 => 0xfffe8025ffc7e226ff936efefb295814fab4a6aefa7716b0f8c743faf663b0a6f2f9d09df23c6a10edb8bde4eda90527ed6b8494ecb5009bebabc705e96d8581e55b1352e4c5ec90e2ec55e1e0ba0062dfe6ef12dd1e0fa6dbfaeb30d9d115ebd983dc9bd887ca38d70844bdd69c6f61d3806238d3461684cf4fe8d5cf2e7da5cd25880ecb8ae1e7ca21c25cc8be71d0c5933e73c53e9485c5095a34c4abecbfc404e3aec1ead472c16b656ac11e2c1abf2880febe4f6e8cbc67f6b4bc5f6c20b0102358afc2ea08afbb20acac3a71beab07f9e6aa84bb06aa3781b6a96ded2c
  | 7, 0 => 0xfab4a6aef7570b67f150752eede69525d8f9f269bf98b147bef1a836ba2e0454a5e2e6eb82092a6e6e21827567d0cec255bbd1f444608fe23ed5279027b801ee2352f7d6199d11721249c6e80ed4e76f0893e0840322b61c003c1023
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa005100000060288040000010200003040a201000000508000000018408004080c4000030406201001824090080006028800008418a4000024041200001824210142508304c0400040084014024406300000100510000012020800000910840416420c13010001003100520c1018c0400420044040000000000002080410041508304c040004108400002100620220a1060980800c502080102841826020020408200
  | 1 => 0x18a0510000085028800004200c40000304412010021262900000c5018800004280c40000210022000018a011000000000840800428044000024406201001a205100800d1210800000101440000000000010000042081000003044080042908402000080620000000000010010930480400629084000021484200000040310080000008400004880c400002040a2000002460900800c5214800000010220000420c1201
  | 2 => 0x182202000008510000000010808000010440400000142020000081101000002088000000210400000010a202000008410100000030800000031440000010144020004884200001020510080011018804004080c40200414c120100102421000001231480000629024000000006101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x183488e203c70a163408c142c48a14244070c0428206041840608080
  | 4, 1 => 0x989181c512
  | 5, 0 => 0x10a13882c992a048711a2428041a3a5841f3c74e1b3464c162e58a94
  | 5, 1 => 0x4680db356c98b060bd02e4680f2d36a162b40a1426308150840a4408
  | 5, 2 => 0x5ef1da57480e9710e443770c10206ed97355c757af688193010c902e
  | 5, 3 => 0x80623c06081b468a9e2432f0a0bf1081e405efd29b7ce901778f442b
  | 5, 4 => 0x62824c860c579a5e81820629db1d5868e1e58dd9b6846d81a6c80c42
  | 5, 5 => 0x18
  | 6, 0 => 0x574a7ca95444509f2934e4d28da14d326cc5728dcb42215ca60ba02b
  | 6, 1 => 0x57455b65736a30a898dd48156a50366e888374e5ab9f2e5ca9c6e5d2
  | 6, 2 => 0x9698d4ba32d7084c6e05580ad5ab96695a656d95d581558514d2e9b6
  | 6, 3 => 0x992c4519c20d55372e9cea06cdc0aa8441b612d81b372e8cea72cdb0
  | 6, 4 => 0x574d5a697469d581555884c98dca9546055949a8d181558538102a88
  | 6, 5 => 0x9eba8c04cad0ca5c8602baaacd2b370185356ae5b6
  | 7, 0 => 0xad80856c0408102182b10c183060204081021808
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_39 roots_39 7 s ws hint
  | 1 => checkCutEntry dom_23 roots_23 7 s ws hint
  | 2 => checkCutEntry dom_54 roots_54 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_16 : ∀ i, 16 ≤ i → i < 28 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 28 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 99 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 99 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 78 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 78 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 11 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 0 = true)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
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

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 9 := S_55.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(0, 1), (33, 1), (4, 5), (4, 20), (37, 5), (8, 9), (8, 40), (12, 13), (12, 28), (12, 44), (45, 13), (16, 17), (16, 20), (49, 17), (52, 20), (53, 21), (24, 25), (24, 28), (24, 56), (60, 28), (61, 29), (32, 40), (33, 41), (36, 44), (45, 41), (45, 44), (60, 44), (48, 56), (49, 57), (60, 56), (61, 57)]
def r1sG : List Nat := [0, 33, 4, 4, 37, 8, 8, 12, 12, 12, 45, 16, 16, 49, 52, 53, 24, 24, 24, 60, 61, 32, 33, 36, 45, 45, 60, 48, 49, 60, 61]
def r2sG : List Nat := [1, 1, 5, 20, 5, 9, 40, 13, 28, 44, 13, 17, 20, 17, 20, 21, 25, 28, 56, 28, 29, 40, 41, 44, 41, 44, 44, 56, 57, 56, 57]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [67333225775361]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 3 => 1
  | 4 => 42
  | 5 => 176
  | 6 => 155
  | 7 => 18
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8362175f
  | 4, 0 => 0xfe34edcafc06df01f6cc1d38e96a6167e78adf14dee5effdddbb69ced8d7c341d2b0fe87cf0d53a4cc9fad02c3e9742cc2a2b1b9c09a7acab127b2c0a4cb4152980d3a2e867cbb4683625cb67c90a5257534694574ab7a3c7208ce825f6929fb5e452ff2590b642348f2cfce48e94d2835fae5d9354d2cbf301360f02f0cae77290e34f422b05b282135e008201b3ba71c94ceea11c7ebbd0c5369dc0b781e4103a705510140aad0
  | 5, 0 => 0x582da56c581f779e5758fe55567c7eba55d90bb5522d937e518247e750442788501eb8e24bbde0974a8920714a2b3b3249ca48454977a7894835802347fd2c6946137a2e443aa9724006248d3d7150e93837851a367fbd94361628543505427431a4710f2fecf1f22ed5ee352d75a4bc2d0e3a982882703a28363fa227b0bc992726b5af2620033625130d482421237d231e3e5f2263aba2202189b31dfaa2761d1b76fb1c37a5991c2fa0c719ec0fe719c3afe7184934c7172e9066164b69a615bd2e7c15311b1d14f1e4a914b3550f13a823a911691bd30fd6416d0d2351b20bf68d020a788fd80977b6b2096ddf5b08db407c065609690366be9b031b2553
  | 5, 1 => 0xbce78ac5bb262ae8b8cf2103b68f0f04b5e8bb0cb54b6f22b50b2ceeb47f198fb3dcdbe1b3a51514b390b1ceb3049e6fb1aecd18aeeeea05ad7c8cdaace95a43aa29a917a8d38ddaa713b14da326f9a0a0aa7b75a063079d9fc69bc19f711dd29e9d4b659e475f629db7f1b39bde96119a69739a99635aba99255774980610f69731bf22922e27b591581409908fbf909003ac318f208eed8e61b0c78df731078dd59d688d2379a588fc20f188f189aa8801feaa83898c718236026c8125a89f7a75b17574b91d22735964f56bbecefb6998bb30693e74d7691c234167d3a84c645eef61612786165eb2c1245e21a5c65cc2323a5c53fb995a2a2feb591f8f37
  | 5, 2 => 0xff21f693fa6c9fa0f9972809f96922cdf95e3ac5f902ff5cf68718f0f667dfdcf55a08faf5484289f31a33c0f0f40cb4ea34497de90ef50ce6de1d96e55b78a8e4f3188ce2eec773e0fbe76be09cb756dc47a911db4da194db20333cdac18e35d971a01bd7728811d61ed399d4cebe8dd4b6fd64d14c4270d1225357cfeb1800cdcd228ecd6fdca9cd167fabcc2ef81ccc264483cbee0608cb21115cc9c45346c986f8f9c855b79fc7c9a440c620a863c3015ac7c26e32b6c23b8a7fc1e21f57
  | 6, 0 => 0x66096fec651a29426446730f61c1332d6051c9965f542ded5f3e9b105e540abd5d261f245cc2323a5b7244205a663c11545cd50b536750585167056c4ecd458b4e2ffb6d4e2f9c214b29f2c94a9ddf6a49ca484547dcd74c470002204637ada745ab9a48449839e444099ede43e2c35c437d8b7f428713274149bbcb40bda86c3d26ceed393df5b338a7ae26367fbd943505427433054d3b327939dc31a0703c2dc3c7bc2d299f7e2c3cc1332b321921270046b1253f9b25241d2fd81ec411581bde04401a81b71a145db8a3145aaf3b142ecbba121598db120450360fd6416d0f6bc1ad0989fe1105cb228a0436a67103b5e5e9023e0b8701bb6b1a0165ceae
  | 6, 1 => 0xd57b8762d3798aa9d1df93b0d1191397cf0e756bcbca5223c99fd69fc7a5af52c771c7d6c73718d2c679b626c3399942c17980f9be2129a2bdedfb5eb4e69fc1b3a11441b2b79cd3b273cd67b0ecc6deb0b46aecafe275c2af7648c1af2a4383aeea3562ad8e852dac092051ab5134f3aaf972f6aaf030a0aa120ff1a8c221d7a6821376a6023ec4a5e25b97a4d17b189de7d92b99574d219852f4fe97bdd034974433399731bf2296035f119360afdc92bc0a0791ef97289132a1138f1965b58e72be008d6b1da88c7e9ded8c7933dd848fb5f98448b87d827b89de802e4f707b69c6d27addb37377fc9e6276ce1bd476ade4856b3e973e6711cf2a6685bbcb
  | 6, 2 => 0xfe0fd01afc3f9204fbf13dc3fb7e49c5fb439ac1f6b9c127f62dadc8f4a6a8c5f34c98b7f1fa7d4df10fecfaf0bdfbf4ee1b43fdeca0c8ddec04c4abe6804f56e595bf03e4f948cde2065f60e02f146ae02249cbdf966d64df84c6ecdd59c1a7daa42842d5b63666d59400d3
  | 7, 0 => 0xfcde5778e8865fd0e3c1d732e335c3d3e054aec2cc9e836fc7ac3e4dc57e2f84c2be4c71b479dde1938a2981782e51cd487a5a2b30ead9672f8f293226460bbe1acbddc71944d73e
  | 8, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc00cc00cc00cc00f030202030302020000c004c000c004f3003300000000000c0c4c4c0c0c4c4f333333300000000c0cc80ccc0c08082222222222222222
  | 0, 1 => 0xc8c8c8c8c8c8c8c8000000033333333cccccc8800000003300330033003300cccccccc88888888033003300330033cc88cc888888888b333000033330000
  | 0, 2 => 0xcc00cc00cc008803300330000330033c0c0c0c0c0c0c0c3300330033333333cc00cc0088008800101010101010101cc00cc00c000c000033003333333333
  | 0, 3 => 0xccc0cc80ccc0cc83333003333330000c0ccc0ccc0c0c0c0000000011111111ccc0cc800000000003300330000000000cc00cccc00cc03333222200000000
  | 0, 4 => 0xcccccccccc00cc03030303003030303c0cc80ccc0cc80cf300330030002000ccccccccc8c8c8cb33033203030202088cc88cc8888888b333333332322222
  | 0, 5 => 0xcccc0c0ccccc0c0c3030303030303030000444400004447030303030302020cccc8888cccc888b333333330303030c0c0c0c000000001111111111111111
  | 0, 6 => 0xccc0ccc0c0c0c0c30003000000000008800880088888888000000003030303cccccc88cccccc8b300220033002200c000c000c000c002020202022222222
  | 0, 7 => 0xccccccccc0c08083333030333330000cc00cc00cc0ccc0f33022203330222000cc00cc0ccc0ccf3333333333322228c8c8c8c8888888b330333033303330
  | 0, 8 => 0xcc00cf030313130303131c8c8c8c88888888b30033003200320000000000cc00cc03333030033330300ccccccccc000c003333323233333232
  | 0, 9 => 0xc000c000c0c0c0c33330003333300030c0c08080c0c0808033003300300030c0ccc0ccc0ccc0cc03000300030003000cc00cc00880088003000300030003
  | 0, 10 => 0xcccc0000cccc0c0f222322232223222c0c0c080c0c0c083333333300330033c8c8c8c800000003332333200000000cc00cc00cc44cc47300330033303330
  | 0, 11 => 0xc0c0c0c00000000300030003000300ccc0ccc00000000333301013333010100cc00cc44cc44cf333222230302020c0c0c0c0cccccccc000000030303030
  | 0, 12 => 0x88888888cccccccf332333233323332ccccccccccc0ccc3333333333223322ccc0ccc0cc00cc0332233220000000088cc88cc88cc88cf322332233223322
  | 0, 13 => 0x44004400440047200320032003200
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x80803
  | 4, 0, 0 => 0x281800e41058a80404503004040018a40c0050e416089864043031240444300404180104183c30e41a303004160830a404242064042038040418005404100034
  | 4, 0, 1 => 0x48830040420ea14400860641608f8640478e80404107864043031c4046c3004041801a4180018e4105401940424606430103004045c300416086034163030e4
  | 4, 0, 2 => 0x4e103004081800e41031300404943004049030043e1800e416082064043c30a44608606416606064
  | 5, 0, 0 => 0x420aa834a084005c69412b183d8a8c2a1800e51aac61500a20615603944042a0072800430786404bc6285ca086005cb5412b183d4a823c5401a5160959514a0958c5801412b1210aaaa10314a85
  | 5, 0, 1 => 0x565400a1ca2c12b2655412f08017282085402d50420a156aabc6150039412b1854928818a403450008300148a8404520141082a84d28b04ac606504ac89500a095950041558c1e54728266c8a805
  | 5, 0, 2 => 0x2c10c0c8e8c0c2a0155942a0072825630003556303001ca084112a0144142ad472821054010504206395ca0998c0c0144386200728210a170a504aca1500a0841d006941086ed8028230303005
  | 5, 0, 3 => 0x45400a5aa09f0c2a0141087a540282565ca80554208a900a09e0c2a01440c2ad472aa10a400a516ac6151ca20a042a0141082a01daa7105401050420a1500a208950039410c1e556a882a0080e5
  | 5, 0, 4 => 0x4aca8034a206285c394142180172825624615500086000680860600b55598085402aa5631480500303001c8209950039608808540282561002e51050a801ca0a00c0c015f82181802825e0170a5
  | 5, 0, 5 => 0x420a8034a095805c2944042a023aa71010aa854e202005ca0958c2a7144042aa072825e30aa85101002e1ca0958c8c01412b1914aa821110a8051050a8086a08f8c0c01412b183d728b0430aad5
  | 5, 0, 6 => 0x105401a1ca084150131412f085402823c5400a5043020600abc6005c39412b3e18028c2a0168e5042258094a084150125410862024282561079550421c3150a082150c0144042a00d2ba04303005
  | 5, 0, 7 => 0x4ac20600a2c12b18b9550218180282105278050420aa114a0a70c2a01410822554282104402e54e0860600a0840c2ae541082aa082821001710504303001ca09c0c0c0141086ec40282563004d5
  | 5, 0, 8 => 0x114861500a08a8600294108a2540282104c02e5043190600a0011f0c0104502a0072a304ac615510527801ca084142aa141082801728b5660615504acf9500a20aa8143941083a00528800b850e5
  | 5, 0, 9 => 0x10327801ca0958caa01412b183c32d4105401a5101299500a20a155039412f2a005288280170e5563002e1ca08f0c2a01413e1801728b04ac2155043030014a20a802069410c8c016a82563ca8a5
  | 5, 0, 10 => 0x4adc3100a0ae0c2a0141082a02da82101142e5056861500a20659016141081874028b0430a865050861500a9d5842a0155842a007282561800a5042061542a001040c010157185402825632b155
  | 6, 0, 0 => 0x8438620141082a0051a610506150039a0821030a806000959500294108185542e6009c4042a014008085400e5000978c2a01412b1855880604206132a018002563079551030a801d0d8582104ca80600086150c0141082830a806
  | 6, 0, 1 => 0x2c12b1855440c2ac400e604202156c0180021044a8050008415004141081810aa86042060400b98108180175f61030aa900398108180175e6162061500398108085402e604cd58c2a018002563030050422e8c2a01812b3030a806
  | 6, 0, 2 => 0x420ae100298002104ca805540840c2aa19502103002e600084142a0141081230a8060420615011d93821030aa864e0840c00b98108185404860420615503980082a0050e504206005c398460185400e60421c0c2aa18108703002e6
  | 6, 0, 3 => 0x42061500d181081914a80654084042a018002103142e504ac61500b593821010a8060420a805c298108183c02e6042021500398008285400e500ac615003941087010a8060421b8c2a0181405630a806000010c0c010108185401a6
  | 6, 0, 4 => 0x421c15002980025e3002e50420a8015298002185402d500a840c52014108085401060420615c2018108085400a600084042aa14002101002e5042020f2a01812b185402e6042259500298108185401c6042061550298108180170a6
  | 6, 0, 5 => 0x1030a805c39812b7030a806460840c2a01810818558a8654084112a01810818554a8654084150029812b1810a806160840c00b98002105401a5042318c2a019382105400a6042310c2a018108194ca8060420a8014399d025630a806
  | 6, 0, 6 => 0x420615017db2821030a8060420215520185821010a8061030a801d6195025630a806000841550294108185405e600084005c294108c03002e604207950029b2021030a806042064b2a0193825630a8060420a150039812b185400e6
  | 6, 0, 7 => 0x421c602a01810870318806540840c5201840cb25400e60420615ce01812b185400a64e206042a01aa02105400a6103021500398108c010a806000958c00b9412b18c8a80604206562a0181081964a806042021562018108cc30a806
  | 6, 0, 8 => 0x420615010d81081844a8060420615004181086e10a8060420aa900298108183d480616084150029840c2b9c00e604206682a0180025610a8055420615003981081210a806540840c62019388185400e610e06150039812b18543006
  | 6, 0, 9 => 0x12b1855480604206150049aa021030a8061030a8014398108c05400a6002061550394008180170e5042061501a5840c1e5400e60420ab100298108183d8806
  | 7, 0, 0 => 0x840c2aa14002103002e5042060f2a0195021030a8064e0840c2a018108185400e60421c0c2a0181081810a806042061500b98008185400e5000958c2a014002105400a5042300c2a018108185588060420615520185821030a806
  | 7, 0, 1 => 0x84042a014108185400a6
  | 8, 0, 0 => 0x21030a805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfef07f079c631040c701c07e718040031ce77dfffe3904bffc72095350a412
  | 0, 1 => 0xefb1cf3c001c6fb7fac7209671f07e0fff1c8246383e07fbac52097c1ff800
  | 0, 2 => 0xce3e08019c6070373cc63ce671f1fedce300800209c618738c03c018e7fbff
  | 0, 3 => 0xce3f8fe1f3ffe04bffc73cf00071bedce31882063838048c73f1f97f58e412
  | 0, 4 => 0xffffcfe59e7f71c7ffc7e0fe7180400fff1cf3d9c631042df872097ff8e412
  | 0, 5 => 0xf8fff0c6619ce18c05001f6e798c410febff825ffe39e7b3cc62082caf5bed
  | 0, 6 => 0xcf318f399c601002188020000071861febfffe59c7c100338c03c043108410
  | 0, 7 => 0xfff1c825f1ffe00b38f8ff0e71fc41031cff0fffffff04adb85209679fc7fc
  | 0, 8 => 0x301b9ee31ff7bec720967180780000e07c1f07fe183ffc73c97fdfff9e
  | 0, 9 => 0xce300f19f1ffe00cc239c0118e0e01efff1ff3e02030070c70700918603803
  | 0, 10 => 0xf83ff0c3dd629e4b38c63c87ff8fc1fefb1c825df63904b38f8ff6e71f07ec
  | 0, 11 => 0x30c04004001c01833cc62087c3ff86131cff7fffd63904b3cfeffe8000038c
  | 0, 12 => 0xa6af7fffdf7f9ffbffff3ff7fffe7f2cf3f8fe1dd62904adf87e0ff75fa7f2
  | 0, 13 => 0x4502c06e7180780
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd345f06006b56700001401ffe40240ffca54c7ff90090000d6ace5151acb7
  | 0, 1 => 0xafb7ff7e006ff6ffff201207fff07e0ffeb5dee0003e07fffad77bf81ff908
  | 0, 2 => 0xfffe0fc1ff93e97c34d6bce7fffffffffea0dc0a0900103fff03e0001bfdbf
  | 0, 3 => 0xffffaff9e07fe42034d6bce000a5108ffc804800000000000d82d079440000
  | 0, 4 => 0xfffe0fc01a04a88c00d7ecffffe07c0fffffffffffb5f728a8d65bffffffff
  | 0, 5 => 0xf2fff2d7e594a18c3500120069ad79cf2bffb7ffffb5f7034001002eae5348
  | 0, 6 => 0xfffdafb81a0008028a8d65b80012823ffffffffe57c168034d03c00011acb7
  | 0, 7 => 0xfffdafb9e5ffe523fff97f1f95fd5bc0003f07fffffffffcbad67bffffd7fc
  | 0, 8 => 0x1f03e1aeb5f72be8d75bffff07e000360b41e5ffe5a3fff03e07fdfffbf
  | 0, 9 => 0xd35af39e07fe42fca294118000d01c0d35ff3e00034070000540b80002803
  | 0, 10 => 0xf03ff2575f6ebedc34d6bce7fe4fa5faf800401ff900903fffabf47fffd7fc
  | 0, 11 => 0xf2c80081e5940183ff20120783ff9480015f23fe57b567034dffdf801ad59c
  | 0, 12 => 0xa2b7fb7ffffffffffffebfe7fffaff7fffe0fc1ff9009028a8fe5fffffaff7
  | 0, 13 => 0x280457db07a0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 106 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 106 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 106 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 106 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
  | 3 => 1
  | 4 => 33
  | 5 => 173
  | 6 => 206
  | 7 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x8ffb2e7f
  | 4, 0 => 0xff9879c8fe290f1fee4823e9e8242a8ae41fbbcce2ea5ebbdbad3025cff9b049cbee0608c4d580aabb442227b907766aad8d48739ba6e6559809632191e8cc3287aa524e8511792c7400a9c17211b65c6998bb30679a64665a06d9ce5678a6a1519b7dda5167056c50c5eabb4a797562470eefd93ff427d2264b942d255507761cb968cc
  | 5, 0 => 0x4b5b351149d65841487a5a2b485bdd21485a1a0e47d5e38d477cbdcb4728e9df4712da5746cfb623460242ab45052580447373d03f5b00bd3f4979303e8a5df23e2244983a053c9835b560253565deda3562301931e8ee4231c1ae2031738e7430ead9672fac42852f349eed2cdaab3f255aeae324e66df72432148e236a7f1c232cdc1a2301506d22791c9520d341a41ec9c42b1e9695e71bbfc6c619ed20de149baa761449aeca13de290813984eae131c67f01276a95210bbb52b0fd2de0c0f6bc1ad0e4944db0d8218a10d64d7280ba20d7f0b04a3370a105bd409844875096637430955c10107b6c15e072aadff06fc7b5b057a15a1057574d201a8de36
  | 5, 1 => 0xa84c3832a82ebf59a50cae9ea3cb0a7f9cf0604899e6903c995048af98e111c797e650a692ba3b14929b06718f546f6a8ec0617f8e6c62458e344e208e163cee8d6b1da88c66c7098bdab3aa8511792c8223b01a8046da747fbac7157d3fc70e7c426bb67c24cdeb782e51cd776682217633680f7517cdda746da94972be33647018cce76dbf32716dad82b868c92bf967ae32d6667f6d43653667d861ee216d618636ce60a8ff9c5f2c9c585eadb9255d9b48db5d20e2f25ac7487c5ab598c358ea0ee557395e09558cbd4154dfc39354c5910754a84f8e53501184531dc79a52fa22df52a317d65288e54a52416325511a2e8d4f08a7674e2f9c214d8bfb60
  | 5, 2 => 0xfe7131defcde5778f9ffe7aaf875437af6b261d8f5772555f4bf56f8ef18e3f6ec24d236eaa575dce8004a91e3c1d732e335c3d3da3cc2ecd9fdb37ad97596b2d9585539d7567f0ed51e6b9fd1fb2e97cff274c6ccbb0b7bcc854c56c2cce36ec240d00fc222beddc13ea0c0c12b96e4c12042a6c0942f47c07348f8c059166cbfe73599bfe2afeabfcd030dbd77b760bc8e5d97bbfaae96b698f3edaedb4f44aed4f51fae56697bad538a05ac4461baaa8859cf
  | 6, 0 => 0x494068f644460e5c4441741443bc545e438ca30643008fa742e5c3df4294d34c41e7d99e41cda71241b0659940a3b386408c29693dbf83563acbc176399ca66b3848117737bbfe1837430bf5358d480d3537f89934e41ba734d6177a343d686b332976b2327c7d0432624a782f9ed8a72ec86fcd2e2278742dbb72532d3836de2c9b71eb2bc8ddfe2af4f3c32a41d7752962e93a270d52a324a78eaa23b7f5d721232dd12100ebab1ef1044d1a404ce9198c7154195f743012d31b8510f573251034f2250f85a7b30ef334200e75550c0ddb57af0d14f4620b8b0e640afefb0508f8b39004c36f2001fcf090018aaa500112603d00c9958b0030e67c00006513
  | 6, 1 => 0xa9550c6ba8c1066ea6e0c42ea5e849dea48729b8a44567b9a3491945a323d1d6a0ffbe869ff788ff9f6683e59f558bab9dbc80f79a0f4b3798cb39c29816f00697d04698938a2981927e6e7c90b5a53b8e58c91a8b84ec7a8b14505d8afb7ec68af95795892b520486eea6478667c429857113ac856ec4e781357f027dffc10e7d1812c87c198fe07b80e0d17b74785079bff56a794d8385780b1a12778349ad761bee3675488a7c747577fd744bcd4e7276daf2704f405f70235e056ed843656c091bb66b5a01f66a00ee9669393e0e653667d864c593d55ee01e1c5ca9234c5b9ff6d75a4c472b58b410995791265b5636ac8651b16e51516491bd4c06e786
  | 6, 2 => 0xf64c7153f4cb49d7f4bed769f432c40af3ab496ff24fe464f204cb47f151aef9f0bb3d21f09884d1ee3f4a8eed04c123eaf3f0ade8865fd0e7ad1545e72101e6e7146636e702f0b4e6a9fc4be68852d7e66f4d47e5537acfe4c76770e23bf65ce0632a72dff51e1cdea8d90cdd9b83a6db02d8fadae6b231da226944d8d4ca31d8a93e84d7f91da1d67b2fbbd614e71ed59c4180d3bb4ca8d210ff83d0b6ed31cdf06ea1ccb48c12cc3269eecc003137c85e8718c7d0788ec705c985c57e2f84c576de18c398a115c1ca31ebc13e1e8cc0ca2c5ebf6964e8b8be70f9b750cc4db70e598cb6f604a9b61bbbcbb5810d73b447dafcae1a988cabd57362a9fceee3
  | 6, 3 => 0xfffcab18ff18b6cdfe6ffb15fdf10938fc88c991fbdcfa7dfb534a36fad67edcf9836007f908b37af71871dff68c5e80f66e4d4ef66afed4
  | 7, 0 => 0xdda09adcd3b21256c50133acc2a4578bb9bca21da323d1d68cff9f0a788d02857633680f6921a5eb6888f6dc66c80b75653667d8433ec291390efd9136487f01
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x21062900000c8310800004800c40000000061000018a0510000085028800000000c202001440a200000000108000002038800000301c40000210022000000040080800003104040009100402002440420000000000000004121080000209884000020006201000820210050051038c00006210040200300042000000807100000040288000028900402002000e2010008203100000000000080064008401510100a300
  | 1 => 0x10a03100001053208000064082400003400a200001080710000104320800006201c40000320022000019003100000020188000084182400003140e2000010a07100000c5210800004201440000314c4200001880510000012320800004881c4000000000001000000708080041038800000501c40000214842000000001080800001044000064990400000000410000190071000005103880000641084000034006200
  | 2 => 0x314400000001c200000008110000000420800000031040000001822000000085100000000508000000324400000019020000310022000008205100000c5320800004299040000314022000018a03100000020288000042804400000180a200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x40888208088901e1c70d181c102161850212104020e18284020c101
  | 4, 1 => 0x10
  | 5, 0 => 0x469522344849821e80f8f3c0811d386cd19305cb152c3cb150450992
  | 5, 1 => 0x47c7ae44c0faf04b172748496ac58acca41ea911252394274a3c6a6
  | 5, 2 => 0x5ab568f1e487b06a71a924eb568f48a5a2966ad90224c542d566490f
  | 5, 3 => 0x1ef139306edd026064e1370e5bb838e1ba4584c10f043d4ab1ed9b36
  | 5, 4 => 0x8cae2923008113244e140845cc44870a0c026fc13e56f561304087bc
  | 5, 5 => 0x2c47214021e081198e9cb15
  | 6, 0 => 0x9b3964d58b24ac4eb07ac58b1649923e5cc9208b9c4f2ccca592649c
  | 6, 1 => 0x56b25d02e7280f963d627a00894f2e72782580a5cb1f2c78f593a6ab
  | 6, 2 => 0x5468cea23e4cf5924c821e713199c4962c1e3d649384a5cea29e4d1
  | 6, 3 => 0x96b0e2c38081170544ccc049814c587094b334410259467ac974659c
  | 6, 4 => 0x95468cc5730149254412c592565192b0b9c053c12c38b15cb4eb26d2
  | 6, 5 => 0x498b9c4c3d62659447d1592cb9c2e5d59c585ce0f934965295247d1
  | 6, 6 => 0x2882925d64b96b25d22e70b8f
  | 7, 0 => 0x1eb07ac1eb078f1e3c78f1e3c7ac
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_45 roots_45 7 s ws hint
  | 1 => checkCutEntry dom_60 roots_60 6 s ws hint
  | 2 => checkCutEntry dom_41 roots_41 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_32 : ∀ i, 32 ≤ i → i < 42 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 42 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5 : ∀ i, 0 ≤ i → i < 176 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160))))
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
private theorem z6_144 : ∀ i, 144 ≤ i → i < 155 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 144 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 155 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 18 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 18 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 9 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 9 := S_61.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(0, 2), (4, 6), (4, 20), (22, 6), (8, 10), (8, 40), (12, 14), (12, 28), (12, 44), (30, 14), (16, 18), (16, 20), (22, 18), (22, 20), (52, 20), (24, 26), (24, 28), (24, 56), (30, 26), (30, 28), (60, 28), (32, 34), (32, 40), (36, 38), (36, 44), (54, 38), (60, 44), (62, 46), (48, 50), (48, 56), (54, 50), (60, 56), (62, 58)]
def r1sG : List Nat := [0, 4, 4, 22, 8, 8, 12, 12, 12, 30, 16, 16, 22, 22, 52, 24, 24, 24, 30, 30, 60, 32, 32, 36, 36, 54, 60, 62, 48, 48, 54, 60, 62]
def r2sG : List Nat := [2, 6, 20, 6, 10, 40, 14, 28, 44, 14, 18, 20, 18, 20, 20, 26, 28, 56, 26, 28, 28, 34, 40, 38, 44, 38, 44, 46, 50, 56, 50, 56, 58]
def mpG : Nat := 0x1ffffffff
def pool6G : List Nat := [68437049213442]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 3
  | 5 => 12
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfb9e08fa71ebba130221c573
  | 5, 0 => 0xca011d10964b65f182b6317d71ebba1368a0cdff56de225751db45434ebd82f34613aaed3a8166bd226651e707f9df38
  | 6, 0 => 0xe96adfeacd2bd370bc615c06a213004785d3f3cd1a38d814
  | 7, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0aaaaa0a0aaab5541540155415402a802a802a802a800505555505055555aaaaaaaa0000000141400001414000022222222222222220005005500050055
  | 0, 1 => 0x15555414155554142aaa8282aaaa8282d0505050505050500a0a00000a0a000014141414141414140002aaa80002aaad555000055550000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x361443514432104
  | 5, 0, 0 => 0x3e5215386c1535c1450351443d51a536c2153521953521450362143851b5351a95385715
  | 6, 0, 0 => 0x385c216035c2150035214385c196035c1953e85c16
  | 7, 0, 0 => 0x385c15
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 28
  | 7 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe7fe39fff387fcfe3183f07e031e38df7fff8200073871c8229418641031e00c07
  | 0, 1 => 0x7fe7fff3bfcfffc73cf9c73ce1801c6000c18e30c403c003effe1ffe08
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7fcb5ffeb57fafd35abf07e1ffe6977bfff1009000065a212b5492cb652a0140b
  | 0, 1 => 0x7fe7fff3be0fff96a0f996bcef8034a007c19a50c41fc006f7f01ffc84
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 33 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 33 (i % 8)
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
  | 3 => 1
  | 4 => 19
  | 5 => 40
  | 6 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x73b1dcb6
  | 4, 0 => 0xf2091182e6985fb5d7f60d0ecef1f613be277ea9bc615c06aa7ed0b6a093fe328f0706cc7f90409a7af64637561e5c3f4f1e37114613aaed41cbce0d3edd6f081de120a80e5f39ad03ce1c34
  | 5, 0 => 0xfa4ec604f9419e2eebacf163dad059f7d69b2777d6365f94d0804a37ca05e28dc56be82ab1c33a37ad35c20ea8e9e0c9a400f5ca9f5c9c509a1d886597600d2093787a548ede7ff18d40e429895310fb79213a05783b3ae46856c29b608aba8b5f0e359154ae14a852c5a8c24e43be274bd0de3c41d8791231c95a62314d5d723121fa25310e01a82ceb4cbb1dd81ac617b655ee11331bc90efafc5a0c99170a
  | 6, 0 => 0xf438b0ceef945754d98acbffc872f5e8b88e7d9fb0c2758fa4e5cfac9e7b792b8145bcac616ad6cd5f32b75e4a8681084a759e843ee011902957f7c720b8053b1a3d9d9115a3a32e12ad22850c99170a02274ca801faf53b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1000508080020408001420000481010040081001204000004204000a1020042080800000080108201448020224421008000000091004043884200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 29 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x142429425194611908418041
  | 5, 0 => 0x5adc55ace57a0e72aca7595eb72da762d4941ce6
  | 5, 1 => 0x5aca75ace7
  | 6, 0 => 0xc681850118d0818463420681846
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_22 roots_22 5 s ws hint
  | 1 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 2 => checkCutEntry dom_60 roots_60 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 8 := by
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

theorem low_62 : Lower dom_62 roots_62 goal_62 8 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (33, 1), (7, 3), (4, 5), (4, 6), (4, 20), (7, 5), (37, 5), (7, 6), (22, 6), (8, 9), (8, 10), (8, 40), (15, 11), (12, 13), (12, 14), (12, 28), (12, 44), (15, 13), (45, 13), (15, 14), (30, 14), (16, 17), (16, 18), (16, 20), (49, 17), (22, 18), (23, 19), (22, 20), (52, 20), (23, 21), (53, 21), (24, 25), (24, 26), (24, 28), (24, 56), (30, 26), (31, 27), (30, 28), (60, 28), (31, 29), (61, 29), (32, 34), (32, 40), (33, 35), (33, 41), (39, 35), (36, 38), (36, 44), (39, 38), (54, 38), (45, 41), (47, 43), (45, 44), (60, 44), (47, 46), (62, 46), (48, 50), (48, 56), (49, 51), (49, 57), (54, 50), (55, 51), (60, 56), (61, 57), (62, 58), (63, 59)]
def r1sG : List Nat := [0, 0, 33, 7, 4, 4, 4, 7, 37, 7, 22, 8, 8, 8, 15, 12, 12, 12, 12, 15, 45, 15, 30, 16, 16, 16, 49, 22, 23, 22, 52, 23, 53, 24, 24, 24, 24, 30, 31, 30, 60, 31, 61, 32, 32, 33, 33, 39, 36, 36, 39, 54, 45, 47, 45, 60, 47, 62, 48, 48, 49, 49, 54, 55, 60, 61, 62, 63]
def r2sG : List Nat := [1, 2, 1, 3, 5, 6, 20, 5, 5, 6, 6, 9, 10, 40, 11, 13, 14, 28, 44, 13, 13, 14, 14, 17, 18, 20, 17, 18, 19, 20, 20, 21, 21, 25, 26, 28, 56, 26, 27, 28, 28, 29, 29, 34, 40, 35, 41, 35, 38, 44, 38, 38, 41, 43, 44, 44, 46, 46, 50, 56, 51, 57, 50, 51, 56, 57, 58, 59]
def mpG : Nat := 0xfffffffffffffffff
def pool6G : List Nat := [69540872519937]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | 5 => 31
  | 6 => 140
  | 7 => 140
  | 8 => 42
  | 9 => 8
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x853f8315
  | 4, 0 => 0xcae013a8
  | 5, 0 => 0xecd663c6ea780ffdd8e2e238cffe7278cf27c8a2be496b2bae3e88509ea95db29bcaa08b9bca15979206516e8170821d7bf6a1ee7beeb6287b76bbc87303b88b6fdb13bb6c7d4b9a64a5c548593bfa643a999a4237ba522733378c1232dec3773181427e2ecd92942df68dfe206d5b260f910b5002d87a6700712cac
  | 6, 0 => 0x6f4ba9e46e0914686dd201ba6b0c454869bedd7b68661ac96853ed42682cfd2d6653a89c6523f3306423018161dd99ef5e693904593bfa6457b0af5255a42a0e52378dbf50e6273650c89b5e5059b7cd4e54be7f4e0d28a64b4bb4824ae5288449c179f048c624f14806c6bc45a8bae33f22f2653b32cff53a536b7e3933d9e438d273d938c2e0b137dcf77a3688dc3f367e2f0634ab272033a99424300aff872dd18cf12b856b0d29e5cffb2619841c23ba552522ee135922e4ba401bcfff9e18fc973c18144a8617662c2617479f1314aef8a614139d0a13d6207b107ce4880e683e990b804d4d0b6816e309415dae05a8461a02a37a6a01a37dca00af79e4
  | 6, 1 => 0xe53e0613e4bc7c70e4b66181e43c3e72e3bf6f15e1dd3455e1a79208e0df6471ddc3362cdc348431da7514e7d819702cd6bf2ea0d1e1c52ad18989ced088981fcecd3957ce283c03cdcea0ebcb170a9fc5f7dfcec3a568e9c3845038c209c0acbf1c0198bd4bbdd4bd2d403ebb813fd2b9b3ed7eb9101d4fb74abf22b6dd9b38b5165039b4b16360b46c5d5ab337dba3b1e637fdb0086c85a77089dda5997082a294fb2da2102666a1e9cd0da19882aa9e64135e95ae4e179546c0c9947b8c7a93bb499791e5b80a8f9126868e6b72c58b0e94cc8a06e0c687f346a287418485807933a87fdfc30e7beeb628794aaad0790f6e0d77e5e3eb70ef6bc870b3a51f
  | 6, 2 => 0xff9551c1fdcdd67ffc38a110fc00842bf7f771ddf5f7e7c2f458dd40ee33adb4ecd663c6ebae1e23e7fad516e647da09
  | 7, 0 => 0x7b11ecbf777e0da775bace977588598474f44fdf7374fb596c3e96666853ed4265ae1f786410c467624af4a05d5abdd15d251b845cb715065bf0c2225bdc9b3d552b3c6151936c0b4c42aaa44c1ac3744bbb64d84a7b1d1a4a4ac2d34a2b4c9d49a5c57f4448cb8140e34bb33f22f2653c1c51473c117c5837bb2d5d3722863a36c90eb0353176fa321833be2e2b7fac2d7eac952c52168029fbfd31273aa6f72726dd4726fa869a260b7d6725cfb6be255eaa5022ee13591d7f29a81d490ecc1d1dc39d1c6ef04219791a1a17f4e3e817bf419b178afc1015e149c415290c8713e1bfa90b1096c10a35b3bc095537f9058964c804e4e8ea0370d01e035edc92
  | 7, 1 => 0xefcb9d11ec6e369fea5edef2e8c5a5c3e3aa86a9e2ed9e90e0a5a37ee0a17cace054a0c7dfa08afddc42c1a1dc0d1f54d7e334e3d121b38ace18a8dbcdb5173bccde8aafcc63b0b2c662b200c62abf24c5f2e1ccc3845038bfb9dd08be0af635bdf902a9bc7ca571b6279907b4b16360b44ffd55af271da0ad13837cab8d8389ab13f961a9848cc3a7f0b8ada6bbb42ea6238404a4f381379eab00239e44acc09d87c4a79b6f9ad19adf2cf29a91164a9a3ab1149a31888196fc4e5696f945f4964c72dd902c82228f9126868ed943af8e9d7d068d4d3a078bbbd9a189aea56a88b2cef286fdd6c9852d37c2838975de8246e06280fcd8177eb814087d210746
  | 7, 2 => 0xffebea1df9bd187cf9668c91f85eeccef72b6a8af6f03851f5e55e02f51d306bf48cf789f3b02e20f2010226f1468a4c
  | 8, 0 => 0xfa359d84e7baf5ffdf8e4de3cd10f587c2d474bfc18ac36bbf51c55bbab4727ab96ac126aecee244a9a90928a8fc3611a0c6aa12a039bc4598c69848915ed34086ac8c4884d2c17574e4160d7162e77e64432f3f630363cc58bcfd235360be5f52652dd5509cfade485c142b42694ba63ce83b323a49496130452eee28910cf81d291e511a28899f16ed244d140ddc321276cf7011c9fc590bedd9ed0a4a18090907828d08cac383
  | 9, 0 => 0xee12c54de5f2c308d43a869fbde6d5228f8b65ae3e51fe3b3d084ce7358f846f
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00050505050505050500000000ffffffffff00ff0000000000ccccccccccccccccffffffff05050505ffccffccccccccccf0f0a0a0f0f0a0a0
  | 0, 1 => 0xff00ff00ff0fff5ffffffffffafafafaff00ff00ff0fff0ffff0ffa0fff0ffa0aaaaaaaaaaaaaaaa0f0f5f5f0f0f5f5fffffffff00000000f5f5a5a5f5f5a5a5
  | 0, 2 => 0x5050505ff00ff00ff00ff550f0f5a5a0f0f5a5affffffffaaaaaaaafffffffffafaaaaa000f005f000f005ffafafafafafafafa0a0a5a5a0a0a5a5a
  | 0, 3 => 0xf0f0f0f0f0f0f5f50f0f0f0f0f0f0f0ff0f0f0f0f0f0a0a00000555500005555f0f0a5a5f0f0a5a5ffffffff00005555f0f0f0f0f0f0f0f00000000005055555
  | 0, 4 => 0xfffffafafffffafaffffaaaaf0f0a0a0000055550f0f5f5f0f0f0a0a0f0f0a0aaaaafafaaaaafafaf0f0f5f5f0f0f5f5fffffffff0f0a0a0ffffaaaaffffaaaa
  | 0, 5 => 0xfffffffff0f0f0f0ffffafafffffafaf0f0f0f0f0f0f5f5fffff0f0fffff0f0f5555555555555555ffff0000ffff0f0ffafa0a0afafa0a0a0000050500000505
  | 0, 6 => 0xfafafafafafaaaaaffffffffffffaaaaffff0000ffff0505ffff0000ffff0000ff00ff00ff05ff05ffff0505ffff050500005555000050500000505000005050
  | 0, 7 => 0xafafafafafafafafffffaaaaffffafaf000000000f0f0f0ffffffffffffffafa0f0f0f0f0f0f0a0a000000000f0f5f5ffffffffffff0ffa00000000000005555
  | 0, 8 => 0xaaaaaaaaafafafafffffffff0f0f0f0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x80803
  | 4, 0, 0 => 0x4100034
  | 5, 0, 0 => 0x125800316a243831655400316482a890e200035282438314a243831419439106282a9312300035124400324a243910641448f000c5a8e121c18a5123400316a3018b14154487100c3287000c3055
  | 5, 0, 1 => 0x1c18b14154487360c5a9412001925286838006a4c4870629448710641a890e00198512300030ca24380065d4611000c2a8e12300035042438006a5048c06294487000c32890e444035
  | 6, 0, 0 => 0x1298391320d8487000c5a46121cc831695800918440035401cc830c1583a2062ce056282500706298013121c003512803910691900c000c58561280399068d8487440018b64224600062d84a00e7c18b60e0018b3c1584873a0c59c6
  | 6, 0, 1 => 0x581c1ab3c1584a60e0c59e63424380062d84a00e00186612a8699062d84a01a6418b6401c88006158a090e0019c64224391000d84a01844c8361c25007000d8a0918640036121d483167984a00e0c58a6121c00316a184a70e0c58a6
  | 6, 0, 2 => 0x641cc831615800c000c5855126400316498487320c5b16121c8833c718a094e1c0036128060316798399062d80562684487000d9789180018b6401c18b481584a0180c58a6121c00316718a095c1c19e6128038316b59007440c5856
  | 6, 0, 3 => 0x38487000d4a090e0019e6128039106298487320c31c66c2438316298a090e0018a6002438316294391320ce05612d4399062d900c320c58565c1cc831615848c000c59c61c2439906718014121c18a512d1999062d8399062c5056
  | 6, 0, 4 => 0x1c25307320d8487000c5b86121d103167184a00edce836002460316294487220019c60e0c59e381584a02c6418b628243a2067184a7180018b60024380061949890e640036001c88006154a09403000365e24391000d84a00e44e836
  | 6, 0, 5 => 0x12d069906ad84a00e8818b62825007069180090e4418a512b8399061984a00e641976401c18b14158a09401d1036128000316499c89180018b6121c880061990890e0c58a6121c18b48718109401cc8361c24391000d84aa0e641ab6
  | 6, 0, 6 => 0x5c1c18b3c159607320d58566c24600062d8989401c0036123000316498380062ce056128038316918a090e6418a628683990671801412300035121d10316c1848c320c59c6186400316158487526418b6282439906c18487000c5ba6
  | 6, 0, 7 => 0x12b838316918487320018665e2438316298a1a401cc83612f8399062d8391320018564e1c00316158487000c5bd67824380062d84a00e0c5bb6121c8a2067187090e640036121c18b149184a018440036282500c320d8a095c1cc836
  | 6, 0, 8 => 0x1280391440d8487062c51c61280c8316498380062c5056401c8833c159b090e44003628243833c718709401c19e6001c18b1415472f121c0036002400316494487320d19c6
  | 7, 0, 0 => 0x12b039906acf38212d0399062dc01412803833cc2500722640037129d007000c5b896834c8316f5d007320c59e0aebc487320c59c76c24399000c5b9412d039906fddb09401c89906ed03837e2cf05712b0391062cf3895c803831679c0090e0c59e38c00a090e640036
  | 7, 0, 1 => 0x12d0399062cbb801230c80062d84a00e0018b14e00007000c585500d038356782b09401cc831691db09401c18b3ced84a00e7418b78025a0706acf39a121cc831671c02f121c00316c004a00e7418b65e25a0706acf3801280383162984a00e88c8316e00399062ce056
  | 7, 0, 2 => 0x504a00e001b200e640031615c4a70e6418b38e684a00e6418b74224399000c5baf1298399062dc0095c1c18b3cc25007440c59c70025607320d5b1412803990671ca09581cc8316e00487000c59c65e25507320c5bc01280399062dc4a00e0018b3ce25007320c5a87
  | 7, 0, 3 => 0x12c8399062c3380121c00316298a09681c1bf3ce25a07320d5bd71c25a07062cf380128039106798487320c59e38e000090e0c58a56c25007000c5b80581c18b3c158a094e8039906e00487226400360025387000c5b2f12d0699062dd789581c18b3ce24399062ce307
  | 7, 0, 4 => 0x681cc8356782b801280399061980090e8818b38cbc487320018b712803993a0c5b80401c899061584a00e6418b14e00a090e6419c61281307320c5b801280600062d9789401c89906e00709401cc8362825007320cf389401cc8316c1da07220c59e0ae00487000c59e6
  | 7, 0, 5 => 0xd8487000c5b0e1280391320dc487320018b38f004a00e0c59e71280399062dc3af12803831679da07320df8b0ae25007226419c74225007000c5bb40e6418b0c15c4ac0e44c8316e00014121c003512b9007320c5bb6121cc831671c4a00e0c59e48e00399000c5856
  | 7, 0, 6 => 0x581cc8316782b800024600062d40090e6418b60d01a07320c5bd7129c399000c5b80128038316918009541cc8316c25007062cf1c7282500732001bc012d039906adc4a00e44c830ce004a00e8818b6002560706acf3001280391000d80200e0c59e0ac504ac0e0c59e7
  | 7, 0, 7 => 0x1280619000c5b89681cc837e19c4b40e641c116e01007000c58560024391320ce3004224380062d9789401c00316e004a0186418b60025a0d320c5b0012b8399062d84a00e44c833ce253a00e0c59e7401cc8316702b80121cc83162980094c1cc8316c004b20e6418b6
  | 7, 0, 8 => 0x1cbc4a00e641b89401c0031671c02c0e6418b0ac243a2320c59c74225007320c5b89541cc8316f5d3a00e6418b0ae25007320c5bd7000048722001a89641c899062dde09401cc8316ebc4ac0e6418b7
  | 8, 0, 0 => 0x25607320c59e70001007320c585612d0391320c586800bc4a00e6418b71c25a07226418b800004a00e0c59e65e25a07320c5bd80025a07320df8b70025a07320c586700d0391320c58570000487320018b60025a07320d59e75e25a07226418b800384b40e6418b72825a07320c59e800004a00e44c836
  | 8, 0, 1 => 0x90e0018b500004b40e0d59e60025a07320c5bd700504b40e0c59e70000487320c59c60025007320c59e71cbc4b40e6418b80025a0706fc59e700004ac0e6418b600253a00e6418b700004a00e0018b612d0391320c59e80001a07062cf0560025007320c59c701004b40e0c59e700bc4b40e0c59e7
  | 8, 0, 2 => 0x25a07220c59e701004b40e6418b700004ac0e0c59e60025007320018b70001a07320d585600d0399062cf05700d84a00e6418b700bc4b40e641ab75e25a07320c59e80000a09401cc836
  | 9, 0, 0 => 0xd0399062c2b2f12d0399062dc009681c18b3cc004a00e6418b612d0391320c5b8012d039906ad84b40e6418b3ce504b40e6418b7
  | 10, 0, 0 => 0x4b40e6418b6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 60
  | 9 => 53
  | 10 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf03f007fe007ff80000c00181e038038030000002febbeffefbf03f0050000100000cc32c82e0b8684688ffffffd1f47903907fc3fc87e0b8784688fc3fc87e1f8784788
  | 0, 1 => 0xf03f007fe03fff873fffffffe1fc7fc7fcf03f007fe03fff803fc3fc87fff87fff88ab174e6419438438c03c03781e0787b877ffffffd0144100104fcffc9ffffbf87f8b
  | 0, 2 => 0x1e03803803f03f007fe007ff87303c03601e07878074fffffff41d438438cfffffffe1fc78478c03c03780007800077ff3ffe7e1fc7fc7fc03003600004078074
  | 0, 3 => 0xfc3ff87e1f87ffffb03c00781e07803807fc3ff87e1f87847880000318000007b873fc3fc9fe1f8787f8bffffffd014417b977fc3ff87e1f87fc7f800000001e0387b873
  | 0, 4 => 0xfffffe7ffffffc7fcffffce7e1fc78478c00003181e0387b87303c00601e07800004ab177e641943fc3fcfc3ff9fe1f87ffffbfffffffe1fc78478cffffce7fffff8478c
  | 0, 5 => 0xfffffffe1fc7fc7fcffffcfffffff87f8f03c00781e0787b877ffe887fffffc03c0754e8b19be6bc7bc73ffe8807ffffc03c03ff28867e1fc40040400000180000003803
  | 0, 6 => 0xff3ffe7e1fc78478cffffffffffff8478cffe8807ffffc03c03ffe8807ffffc00400f03f007fe03fff803ffe881fffffc03c030000318000007807000003000000078070
  | 0, 7 => 0xabd74fe5f97b87b8fffffce7fffff87f8f00000001e03803803fffffffffffffc7fc03c00781e0780000400000001e0387b873ffffffffffc7fff8c0000000000007b873
  | 0, 8 => 0xab174e65f97b87b8fffffffd1f47903907
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf2bf257fe007ff80054c001834090030020000007effffbdffff2bf2501000042000cd72da8641961562affffff83409043002ffffff8741965762a000000789e21a81d0
  | 0, 1 => 0xf2bf257fe1dfffe2ffffffffdbf6ffeffdf2bf257fe1dfff80ff2bf257ffe27ff9d0ab030e6439498c99dffffff8761de57e2fffffff8100004200054c001fbdeb1ab1d2
  | 0, 2 => 0x2409001002f2bf257fe007ffe22fffffe0761de54e2dffffffe53949ce99dfffffffdbf69ee9dd0d40da8001d80062fab3ffe7cbf6ffcffdab3ffe04214e54e2d
  | 0, 3 => 0x3cf0789e27f97f2ffc30f8761d80780f003cf0789e21e81d0003cf180000653622000001f89e21ab1d2ffffff81000653622003cf0789e27f87f000000002409611622
  | 0, 4 => 0xfffffe7ffffffcffdffc30e799e21a81d0003cf18661de57e2fffc30e0761d80480dab3ffe64394fdcfbd003cf1f89e27fb7f2fffffff99e21ea1d0ffc30e7ffff9ac9dd
  | 0, 5 => 0xfffffff99e27fa7f0ffc30ffffff9af9dfffc30f8761de17e2fffc30ffffff82784f54fcf19bc6b673662ffc0007ffff82584fab030e7cbf682484d00000180000003002
  | 0, 6 => 0xab3ffe7cbf69ec9ddfffffffffff9ee9ddffc0007ffff821042ffc0007ffff820040f2bf257fe097ff802ffc001fffff823042003cf180000652620003cf000000650620
  | 0, 7 => 0xffc30fe779d98f99fffc30e7ffff9ad9df0000000661d80580ffffffffffffffeffdffc30f8761d80680d0000000661de15e2ffffffffffe27ff9d000000000000611622
  | 0, 8 => 0xab030e6679d98d99fffffff8761d84780f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 68 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 68 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 66 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 66 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 66 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 66 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
  | 5 => 179
  | 6 => 846
  | 7 => 1018
  | 8 => 412
  | 9 => 40
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x556dff525398ddd05304289c50e627364de27a074bd5535049cafad5474dbbd241d0446541ce345841bd284d406e31284055ff303ff547583fbdd6bb3ef0fc4a3df8ab613d159cb43cc0579a3a8fea073a27369b37cc05d2367425b73657ff8835b45b57352d38213167305c2e357b7f2e33d6712e2b7fac281b748325b9333025a7d6a825897d60247e4429208c957c206b09581f1d88a11e24d9d71dbaf1801be8dbc718506ff617479f131699548c14489e4113b60cba13ae63961244c52f1181cd931116a9fd0fbb331e0b792ee70b0544150a8a10f10a5830d309f6484809cf69270874b140059569250409939502fe8ba60243bd2500f161e400aebeb7
  | 5, 1 => 0xb5bf51dfb54a5b54b440ac86b337dba3b2b7f203b2b64cf5b2b30837b1f23d77ab2782ecaa5e41ffa9a90928a6f580a5a6a5b930a5554801a3150274a2da26dea2d9bc559fd1f5569fb46a0b9e9fad779d02dfa09cd85c789bdbc9429a91164a984539e294ff5b0c9425e03b90429ddc8f90c71b8ce9ebfa899940d08904fd0f88491f308436d620841d45a7838228d782a5737a814c89057e1f268c7a2646387a1db4ee795c5ede791969e078f06315787279e1782118f7762366bd73621083709c934d70806d1e6f4ba9e4690d2b8a690926196853ed42672dbd146501255462768db1603380ac5fd0443e5e366ac95d9aff015d0e4e6c5912a71257f65c38
  | 5, 2 => 0xfff8eec8fea02b72fda3983cfcd59d94fca38f7bfbd1a4fcfb721e13faa5dd41f9f083b9f72a4ae9f54635d1f502e3a2f4d9e85af48cf789f3e698c8f3ce2068f064f133f02754f2e87326d8e8469990e7fad516e5c1f57ce4f2253fdfc572e3df1ddfa2de3609a8ddf4172dddbe70e8da7de233d95b3018d8c81b0dd7cfa7f1d65e72c5d5f2832dd490308ecd1ceefacc8f0977cc63b0b2c9a83c69c6c8f44ec6865121c3050758c1981338bd4bbdd4bd053025bcbc8488bb72d0d4ba91ad74b9ab2e10b89b67d3b60d7383
  | 6, 0 => 0x153cb616153a97ca1441f442141c384113e4a1d713e3f3c113300db812deeb30128a74d01276cf701228ac0b11e16436116f280c1146a061113dd6791099bc60102c5110100f70f60f8ec4c40f8753bc0e311bee0e1f99bd0ddb928b0d7363490ce41f200c996fdf0c73a9c10c4b5e7e0c288a640bc672780b8dbacc0b8d8ac00a8a10f109f3266c09a7025e098adfd9098401cb094afef50926892508cac38308aeddb7080bec6207c9039907411b64067bc512053d705c05315071050a393d050a3681050480a204fe2c1004a2bd2d040408bf03d7ea6403b4e97e02fe8ba602ed2f1e02c87a42026ae9a10209839600a112a9009f968700931ee6003f8443
  | 6, 1 => 0x284208ba27ec2f9027d3b05e2743d0da2717116226ff6e5d26829129260b7d6725cfb6be25bf998d24bab082245943ce24492866237f410c233c4c0e23369e3d2306a9c122b3ad6721f3c77f21a8752d218273bb2178bf5d20b4234c201c11d71f572af51f2dd8551f138cce1f0c72451edb39cb1e95fccd1e6cfba81e3414421ded90971de2c6af1d1b03211d02886c1cb27d3a1c5a4b551c17219e1c05a1eb1bd22f1c1bb507b51b6e9d7c1b59c8011b3d22bd1b0cca9e1ad5671a1abf757b1aa6d5871aa34f4c1a1d36f319d3351f19b4315618e27992182cc53818168c8717cba5aa174d65f716fe5c6816f38a8916b7c3e01634a08215ca9db915ab1f08
  | 6, 2 => 0x38924e19385f4f113799f47937745b0c367f2c043657ff88355b823b353bb4ae353176fa34ca617634b7db05347c3e9b345322e833bb47cf33698f1733637c2532ddceec32bb3f0e3284005e3262a5d131e6caf631c74a3531640cea310ce9d630bd8cd430a724d13089ccea302988832fe7f9062fa7b4fe2f97e2332f966fe52ea50be92e5b02ed2e59b84e2e37fd432e357b7f2e33d6712e13cc322e0e27082da50b052d5a113e2d43d6d72be519502be4c9192bde30552b69f0372b1a93352adc29502ad720862a84795e2a6414de2a5366712a518d4b2a3bc4ea2a2e991a29f252a429b5cb38294a4b40293f80ce28910cf828866a3b2884ead1284ff25e
  | 6, 3 => 0x4afed89d4ae9d4774a95cb824a62d2684a4ac2d349d1bc0449a5c57f496b041b48facd0147a70187479de4b9474f7241472012d246c1dd754650f7fa46148eaa45be97c5459cf5ea455eaf7b44c8957544bdc44f44b1dc644473f5d6443c538c43b8d2c643b34d6f434ef6bb4302958342694ba642681c1042467dca4228310c421f777f4203da9d419260b741375e7840d5f86d3f03f1ae3e5c46423d5f9be43d5df6d63d159cb43ced7e443cc739f93c6702653c59407d3c5555cf3c45412d3c1325013c02dbeb3bcbeb603bad18b83b9af0083b69b1043b4adf8a3b42a9cc3a67f1d93a6365ee3a5ad4a43a3e1eaa3a06cd0e39997e943956899639247a23
  | 6, 4 => 0x5e2eee9c5da7aea25d7b90475cdad4315cd526605c507e365c148a7f5c0133825bc51dca5bbf863b5b8b87cc5ab5e2cb5a9ea3f35a647b6c5a4143fe5a3b125359ba99fa58d2467f58bcfd23589fab3f588dc87b571fb99f56e7870f568621045641a697560e105f55fc28665572b4c35540b4e85534dd7254455daa5433135254269691532ec84452e8ad18529b1f5f52057e6651ea31ac51e2b6b8518778905175d38d5168c7a5515d414f513a8f41512a565f511862d350ddb45e500a4b504f9033a74f5c01c44efa9bb94e7894034d702f384d4a62864d4a1d104d3b43e14cf4a2974ce627fb4cabe2f84c3fd8204c3fbd194c2bdd8c4ba5ea324b9795a2
  | 6, 5 => 0x722dc004714c1a66710682ac70f5879e70c8aa3670a7999a7085d97970806d1e706a1825704ecc8a703081c16feb3aea6fb471136faf267e6f7399a86e3dd5816ded31a56cbf0c1d6c8bd54a6c6faf1b6c2686156bcc51ee6bbaf5666b12cdef6b02950d69dc6b1469904ec96921b28068c3473f6898d5af685fb59f683eb0d86770151467486de66741f4966732a05b670e4f1666de994665de81cd65ba73e765519b6064fc6d8764d7174b6452d5f864432f3f6410c467640214a563ce103e624bb72c61f000b761ed833261d3c4c661c0253e618eb587616c3e70616a7c9b61543cf8610d50646072a487602bb2d360131f4a5f6aa0325e65cfae5e638eb4
  | 6, 6 => 0x81d6aeac81d532ee81c6524f81ab1b1681a104f9811616e88112f2a180fe47ff8026181d8015655b7fe6edec7fd5a8d37faa8d837f716ad47f557edc7ee2d21b7e55250d7d983cf47c3c88a87be505ed7b4c1b107b43f4367b3832d67aff3f2b7ab6a5a07a92f19d7a5fb10c7a4b29617a318b927a1db4ee7a0e688979e84dc6798819f1792121b87910fa09788e2102782118f777da1ef2777e0da7768f6ffb762366bd76158835760cf6eb75f3ddf275f0767775b0e8f4759d5455754ba0db7508abdd74e4160d74b8980b747dcc3c747502f874714ca674668c4074391d8f74297a2b74105af473c503a873893cff7357d73972f511b972cfe904725b80bb
  | 6, 7 => 0x94dcb8f694435a4b94347bdf940f2e2193fa371893e3079093c113ad93a967789396a57892fab41592e938b7918b27ac904c22ee8ffba56b8ff6cb368feeb9eb8fe4d7aa8f3795ed8f2a56a58eeacef28e6dcb408e4f04278e0246d28d8accb48d1779788cdded6b8cdc78a68cb045db8c9dff558c44403d8c3ef05d8b4f7eff8b2600b38b074fc889e3da458993c372897312d28965de758947d5538922517f886b1a7e87e1531687dba32687c5705387ab5018874b395c870cac3586fdd6c986f211d086e77cba864a50ff85fce51a85ec87a985e0aa58859b6b4585756256854d8722854472558523c23f842a7a5983b2fc95838975de82eafd3b823172d8
  | 6, 8 => 0xa9b57459a9acb95aa9a90928a99f53eca98c14e6a8fc3611a8cf2ccda8cc9903a863ac35a8117e7aa80909e5a7dc414da7c310dfa75eba2ba6bd5cd7a6a3b548a61abac9a5ff1532a5e362fca5a6f3cda5950041a582193aa48069d6a3ce9315a3cba997a3b8c16ea3429f18a2e4c2a2a2da584da2d44f75a276c6ada26c01a2a1256024a0f31824a07a1d369fdbaed09fa5260e9f25c5d09f1c389d9e1b6e829e097af69dfb909e9ce219949c1e7da29bfc06839baba7529b6fe0a99b2461729a38b531997fd69098c69848988e3d449870cd4e9862e6589845ffaa9804491497bbeef6975f4bc0970341c796fd93f696c31b389689f958958a54ff952eb134
  | 6, 9 => 0xbedd4b28bdc9027cbd98b1bdbd875535bbaf3dc9bb7b621ebb72d0d4bab17ac4ba6e85c6ba04a7adb97634ddb90b3fb1b8d6046bb826fae3b7af4e02b7905fd1b717f2d8b701e276b60d7383b5f6bc50b59a700db58596fdb5632c1eb5150067b4c31c50b4a98126b47048c6b4623a6fb44ffd55b423b87eb3c2c3d2b340793db2cae767b291787fb255b1d6b1f1af33b1d58904b1ca4aa8b1308f7ab1046607b0af902bb02fee83b01c4b88afa75912af740e71af4f7117aecee244aea73400ae91d192ae3841bcae2c75c3add684e4ad2d4848ac32f827ab144412ab13f961aadea1c5aad1a0e5aa98f13eaa905ff4aa8df3ebaa624770aa522d42a9cf09e4
  | 6, 10 => 0xd1e24f16d1d60031d142fc1fd121b38ad0acf0f0cfec57b6cfdc155ecfb09ccecfac5f8ece18a8dbcdb400d7cd56adafcd29431ecc63b0b2cbfe4535cba8ed7dcada8d87ca9dde07ca8deb86ca62abceca386edac9525e5bc9406acfc93abcfec8a3c825c88fa3e8c841a116c805da6dc804f5a7c6ff7f9cc662b200c62f7b2dc6203098c5cc741fc58bf206c57c01e0c54e6e49c53793e8c52fbd5ec5243708c4fd7d28c4d744bdc4b8fdc9c446b34bc43f20ccc3e1880bc3cc3249c3826268c2d474bfc261fc08c12e819ac0df32abc0b61bcbc0aaf448c07a5522bfeaecbebfd4e13abfa92e9bbf744272bf6cdfebbf481acebf4214bbbf00b5fdbef54143
  | 6, 11 => 0xe5c69d16e508106fe4f56137e4e66e9fe4b3578ce4b2cc35e45063e3e43251c7e38ea0dde37a1951e32a9d09e2ed9e90e2eb7b36e2597490e204cb3ae1eee800e1b13779e1591614e0eedf3fe0ccd571e0a8290ee0478c2bdfa08afddf8e4de3df5aa857df08fdcddef12d05de0457a2ddf4172ddde60863ddaeddd4dd4aacc7dc7c1a2edb06c048dada4b4dda9f336bda720627da592f1bd9cd90c9d9c5e934d9adb2e5d99a55c8d99085a0d91510b7d8764fb0d8327f90d7d09fe9d7682babd6d0bdebd62bc097d56d262fd54e17e4d4f91ed3d4b75d0ad4a92aaad490308ed3d5abb2d35e5d9ad348fa57d2c5456fd28a0241d2555ac5d2161fc4d1ec2c6c
  | 6, 12 => 0xfb0049f6fad6b9f8facd2cd9facd09bdfa916630fa51ae7cfa0d880df9ed8de6f9668c91f8cd7fa2f81136a9f8099d27f8092588f8055c35f7f17012f7cfb9e8f7afc2cbf7920655f78b9751f76ce666f7616010f70a7785f595c86cf4d9e85af42ae541f40d0de9f4033eddf3dc5b14f3603ad2f3181916f2c13131f27d8eb0f25ec797f20abe3ef1aa08f3f1a64660f0f2259ff096bf7ff01f9a2cefd5dac5edd821c2eda548b7eda42904ed1e3792ec80e682ebed0ba4ebdbe92eebb144fbeb940d0ceb1a1e6ceafd6f8dea99dd29ea78e15eea1dd916e9e0b8e9e9ab169ce977deade8cfa196e8cdfc88e89b8004e84a9c8be7fe2811e7772d12e61408e0
  | 6, 13 => 0xfffaf671fff8d592ff90e180ff796bf5ff5b3f33fe777aaafe0d8f55fdaefc54fdaacffefd5ab92bfce0a3e1fc9e00b4fb6d2ecffb0d5766
  | 7, 0 => 0xf8eb4710f4449ac0f3e15f00f0af8d30e66c2330e3da2680dbbbcde0d31c24d0d0b4b9c0c4769210c0d85e20bcfd24f0bc9634b0baab2600b8f209e0b792ee70b70e1e80b69d8880b56d81a0accf95f0a9cd3050a4a18090a3782cf0a3514b60a01adfb09eae1f609d39466097f42550931d2630895d519086df8bb0868b13b084ad9e30835910107a1618d07983db60721900506fefd2b06d133fa06a38a2f0684d944067952ee0674bcee05f76a1005f6b71805f4b00505e7fff805e7d4ed05da15a005ab6a77048198dd04375bdb03f06d2503afd081038c16710342f9cf01e314b1016a1125015f401000c1fbd100968f200048bc1c002ad79e001528ba
  | 7, 1 => 0x222383cc21a95e2620b2522920892a781ff874121fcef5c61f7d5fd91f4933131e9e8b601e896e6e1de4ce581dc8abd31d64551f1d58dc7a1cbca57c1c54452b1c023d801bb5a1481b9b06e31b5deaba1aca7bc81aa34f4c1a939d131a28899f19ed676819ea89b319b45c2419814002196c97d41948027b19424c9c193bf80a19132ffb18f4e10a18e2799218b26e221846bc121769b970172afb18171a39bc170706f51706463c16df86af167e891b1654102915bf0bfb1571fd28150a5ed514dedea3147d503d141c073513f3fba013f304c2139e8f9613990b2d1357233a12777640124b5b4f11c9fc5911b2f3431158bc8d10c2774d108dfb000fb172a5
  | 7, 2 => 0x33f8b6f933e033d933b8069c3394f6ef338c9ad2337136ac335158c8327f6bf2317445cc3140546630da716d3045a052304264e5302c87ea2ff2d3af2f7aeeb72f6289282f244e602f1333142ede5a1a2e65c3952e1f778a2e1d7b042e1d68462dcd64312d4ca52a2d47d4242cbfb75d2c5458812c4ce0b72c13df762c0971a42be9347d2b8b31f12b410c012b3290202b3156832ad101ba2accfa932a4e745f2a24bd7c2a20277c2a05480829b5cb382961a88329542023289f0ccc287fc03c28641b1828226dd12787b39d2756ac292708e52426fb2ed826c840ca25fd7cc625a1eb18257c50e3254c93602549209624bcee0324bc32c923aa13392359e720
  | 7, 3 => 0x426fdff44251982c424039f7423f8f0e42037205418c37e74120762440fd5c8940e06b1a407b06a4401bfc4f3faa646c3fa28f6c3f3e38b83f36e8fe3f19f54a3f0b3c833effebe43eafd5113e6c65143e51fe3b3e05e9be3e0301fa3dd895033dc18b2f3d3209773d1d96433d1bf2473d084ce73d06d4c03c88ceea3bc972183b819cd43b7148763b54dd5c3afcbbf73ae45aa93ac5a44a3a6372fa3a5ad4a43a57310839468bf83904deb138f267cf38c12eb93899b8e13890ad6e3871e65537f131a537746a37374475bb36cc8fb136a7408c365733d6362f04403620a030358f846f3582312935747c4034f1ef4634aeaf24348ee9a3343ca414341c5d50
  | 7, 4 => 0x5337d3cb52996d675271f78f52652dd55247b91a522d1eb551db4f1a51d54e515137f1ff512b4a3e510505f350fcb6f250f4e59f50a4ce5f509321c95043763a4fdf1f864fa77cfe4f88ab844f5a6fd74eafe4014e8c23dd4e4499084e10be834dfbd1424d65158a4c8ee3d04c5123cd4bdf2cd74bd7c0734bb227064b9779ef4b3259c04ab44fb249c8083c49c53bd349994e35497980a848e3e494489f703e4869a69c485c142b47ef23c54786d79f473a6d92471b9ae646f81aa44646e00c462496f045e42abb459ded534566e49144c798e444b0b53e4453a78c443c3cc74425c50043f8662a43d5ae2d43d43bdf43a6d47542fccdc142b11f72429bb670
  | 7, 5 => 0x632afeaa6205d88361c7627361c5063d61882e806187e90a60ec268160e9aef260d3573560b23f4e605f38b4603055b15fe3b62c5fe245c45faa2c4f5f83829a5ef7a2cd5ea826855ea09e625e88f3ec5e0044cb5dc250ec5db8f5195d97f1e35d5b806d5cedc9955cea96295c8048ac5bdbb0b35b212d615b1b4a615ab8a9c85a3f2db65a1effc559fc63bf59d9b658599c7b755996f09f599470e75984cb625981e11e58c2ef5958acce975874c9ef58612ef158039e4a57b45fc75740617d573ab3ac57106ce856abf8c1568a8be4568449c456713ef9565a3d7756590b9555eaa365556da6c7555f10de55073dee54920a805360be5f535d66b75341bda8
  | 7, 6 => 0x727eb1f8722f623071afb5527112f25a70e8ab9670afdf3670596b3e7055ce3d6ff02cf26fef564d6fc2e2136f8a97656f7150776f529f8c6f4719366f2bd0b36edf7c9c6eddc44e6eb17b956e7f0ff86dfc673b6d8847ba6d1012796c873f416c6faf1b6c3d6c836c1448fb6bf616126bee9c076b43aaa66b40c6f66af2f3f26ada9cdf6a161b4269904ec9698fc2196921b2806864628b6855469567e20fe067bd3c8767bb93eb678d779c677efbbb6768cb3966f87fdc66c0728d66a8384f66824f02667cc29c66434a606640f86d662082b2661b4a82661766a565c5448a65a6939f650c780064c5cdee64a6aa8e63ae5c09639d7a81632e21df632d205c
  | 7, 7 => 0x856cdd14853353988508695584d2c17584a412a1845b963e84135e95836650848363c3f6831f98c682f9f12e827ba17b8265946381e87e9381c4719281b03fda81975c23809600b7806943d17fefa5537fbcb9d87fa9ffa17f8349fe7f2619507ec9c7b37e6ab89a7e687d3c7e5eb0787db5944c7d674d9d7bd8a2127bbd0dbf7b1c65407ad9eee97ac3e1087a5ac6337a38ec477a0542d979c53e6079485f6778cfe17b78c8bc00783fe09f77dbdffd77cfa30e773a9c7c76898326764a93397614105e760fa0f076010ff075fdf13875a83ece759208f274fb6bb774e4160d74df0af474b07081749519cc7440f11774391d8f7425f87573c1a1c17308071d
  | 7, 8 => 0x9553e2e29553881e9550be9b954a07bc94e03be89460030e9437159c941374cd93d1e256939ac0db934ff48a93209e1592f283c492ecd5f392caef7392b684689231eb7391dee97691a566ae915ed3409044a3f69038c5d3902688b99022d1e78ff3586c8fd2498d8fc8b38a8f8b65ae8f6725d98ef4719a8ee9f6128ecc8e8d8e567b1a8e49be7d8e26e5f78d5eedb28cecb1888cdd34a38c3afb688c37c8d08c27ad688c17eaec8c127d8a8aa2abe88a5d0d3d8a3e46248a31a9ec8a2e427189f119ae89eeb4ee88b602fc8816f95b8802cfa287b698fb87a613e0876c51a886f211d086bb989c866b8bfe865fd91e86453eb9860993d585a4cbd1858b8dff
  | 7, 9 => 0xa241eaf0a24012cca214873fa2145240a1d2a4f9a18ed7a9a1554572a12a7d82a11a44a0a093d74aa0855b69a01eb4169f8d4af99f8adce09f67cab99f63ccad9f451bc29efcca889ee6dbea9e5b439f9e56811f9e4ff7719e3bb3879e33d4ec9e3136e39e21a63f9deb9d439dd18f6c9daa7bcd9d3e8f329d1ecbc39d1a39b09cf729b79cf414049ca8e6789c6d66999c6bc1339c31e4e49c26f80f9be91c129be3dfda9b9703f59b94680b9b6995939b4d323a9b4a782f9b2fddca9a43ff86998891f099823e4f990ffb6b98bce30c98a20661986846539836ef2697f0c88f9773f4429747c87496fe905796f7188d96d01321969c892196159a6c95e8e710
  | 7, 10 => 0xb3686ebfb35a0497b318891bb313de72b2e9c169b2aea4a4b23ccd8fb238fd55b2126da6b1fcb580b1d58904b1a2527ab197c2b1b1838f47b0b3b2e4b08e6291b039d27dafe9734cafe9653dafd5efccaf7e5c2daf552038af470c66aedd696eaeba2964aeacd1bbad9c843cad216dd4acbf819aac803bb8ac749abdac3c988dac354ed9ac203c81ac0b8d85aba7945fab253e7aab00e732aac7c552a9c34916a9b4fe63a9744f92a8ca0453a8812645a84315e6a7e73372a7e0726ea7cdb22ca77d9b59a73369e3a7070867a7021b01a6ae84b7a6768364a5eabc38a5c8f3a6a56fdc20a4f4b66da39c9fa5a375a935a37561e7a3731f65a3289aeca2c15a56
  | 7, 11 => 0xc33bab5cc3248b03c31b6e35c319e2a8c29d9c4ec24fa766c21450dec1bbb61cc18ac36bc13db046c134c3bac11eff5bc11b76cfc0172bc1bf851e63bf5b1032bf52f044bf1c6dbfbf1361a9becbbfe5bec1af2dbeb770adbea9e84dbea0136abde7efb4bde6d522bddd1fe6bda5ba88bd97d8e1bd0a64fdbcfe4169bcf1f0f0bcd7568bbcac7453bc885194bc5ead4ebc4f4a74bc46d5dfbbecc5edbbe229d5bb5c21e8baedae10ba89575cba5b19f3ba2fc850b9ca7d3ab9c6ad7bb9947db6b92347fcb82e8fc8b8097591b7f68d68b7e48be1b7a8f6efb737b8cab6fb5ba3b5bba826b5b77e2ab5170810b4fa81aeb4d32803b4acf31fb443860bb4002008
  | 7, 12 => 0xd4f3c4e7d4e20f43d44fcffbd43a869fd43358a1d40806fed3b20e6cd39eec29d37fe0b5d2ff7e6bd28c47b6d25c9cead206ce76d1ef78c8d1de9714d1967357d10ff778d10ba971d0eb3043d02ba646d017d114cfc2e726cfb93b24cfb92e18cfb6afd6cfb09ccecfa4200dcf65523ecef74cf6ceef46becee52cedceac51c0ccffafb3cc6f3e13cc64c6ddcc5b0663cbfd08b6cb7d8f0bcb76685acb349801cac730a7ca6f9478ca546425ca04774ec9f97420c900e84ac7d9c888c7c56915c7703efcc72a8082c6cf4479c6901734c6303997c61354fec5f87b2fc5c197f6c59b687cc53b428bc532c1fdc4b85152c42f0338c405f0aac38d3d11c36d5f1b
  | 7, 13 => 0xe3487461e33d926de306b28fe2c5f762e24c29f7e1f35799e1e4d452e0fa41f4e08ef68ee04d6edde04bd3efe03c112fe00a17dcdfe6b977df99d6a4df8e4de3df8942cadf604d6adf185981df138139df0bc77bdeeb28edde760516ddf40d37ddebd2b7dd7888f8dd22f5f6dd06e3d7dce1941fdcceb28adc7f6d10dc018a2adb3d4b96daf3b57dda4e060eda24c52bda07a48ed9ef6a6fd9e3592ad9e0ee8ed9c9be00d9b89b17d95bb36bd92947ced8c624d8d8bdf33ad8a69f11d869e4eed8585dadd852afdcd809fe43d7f17e9ad7c02e62d7ab8a96d712a0bcd6e7a459d6a04de8d5e6dcbdd5a576d8d53d7563d5382376d51f7162d51cfea5d4f3e7c5
  | 7, 14 => 0xf0c49457f09b91cef073da28f04f03a7f04df3e5f0296f4defdf8af1efc95a94efbfd818efa703a7eeea3911ee803053ee729b35ee12c54dee0b5cc3ee0296c1edf34286edf00c4cedd62f9dedc9d09ced71d8e9ed0fcc39ec0e6be3ebaed3bfeb479942ea9237dae9d791d3e9cd159ce9aaf229e97deab7e975ef70e93d90ece8cf8ba4e8b32ee1e88d9bf5e881f5cbe85a7ff3e7baf5ffe77177a8e7387ee2e7031169e6ed781be6e489dbe6d3c175e690576be6801e89e6334511e6201b10e613cc2be5f2c308e5eecd8ee56720aae542f83be504fe09e4eabceae4af7aafe48ad407e46f7636e42a23b0e405ac2be400b320e3c11d88e38f2d78e351996c
  | 7, 15 => 0xfffea3a6fffe1ab8ff945926feedcda3fe971ab2fde8e296fdaefc54fd93ab53fd676c26fd52bc6afd2dc956fc886885fc3bf40bfb98b5bbfb88fb78fb3e6e67fb31eed1fae2fda9facfb439faa5118ffa72eb60fa605b97fa51d4daf99a11fbf949fb28f945dc69f9042433f900b2f0f880c6d4f7fee982f7628f69f71784c5f6f4ac3ff6b5bc52f697408af67021e0f63f1f25f6080778f5c1194ff5ba77d0f5a26864f596e20ef49b5184f490429ef420034df41bbb30f3e0b20ff390d9c5f3733036f346c9c7f30ebd43f2d31e8df2afb1f4f242239cf1eca9cef1d06b38f171676ef0c92a57
  | 8, 0 => 0x2900b4f728a5bcb426c74c0624f1d90e249231972232fccd21f40ce021a9023c216845b42085ba6f1f505e561f28e87e1eb180c41eaec2be1d43fbd41d0c61251c1160c61c02e4e51b9b06e31b5f5bff1ae554351ae156291ac2a53e1a6beff41a51558f1a3039c419b15e68196926bf18bc18ae18b98c201867ad14180356601512820214ffc7cb147be17a14755aa7141f8fdd13b478a212d88d17126ac74e122bc8a911b6e00f10eee49c10af5719109989db108a8de80f1c517e0ecd7e060e9e27910d31a8270d2c2e290c5bdf350ba05b630b8bbf6b0af1fed60a5133e1085dcf4707a3890607852a5a05af33680545f51c04338c7802e9db2401dd076b
  | 8, 1 => 0x4b0d46544a6cd03a4a258bc548be36e9479295b946f3f1d646d9577145d1eda1452bb7f644aae8624433319843cb0728436b49e54307780a42ed440f42a809fe41e4c453419260b7417604ab40fd5c89409e34a43f643da43f521ef63f1911403f0ac68d3eca17bc3eb72f933d9f9c853d0bb5b13d084ce73c8ae61d3c79d3023c5cd0913bcc4b8e3a1aa6c2387f886f37a8b67b3797b31a376a4f6936fa74a836aa157736209e1535db239334bd92e333dbc03533ac49493386ff0d31c32ec331c1895d31b30d7c313507a630bf5dbd30797d6f3069bd2d2ee5f83b2ea7d59d2dbb214e2c9d909e2c8995d12b5379482ad2a9b42aa950482a36041229e93d17
  | 8, 2 => 0x7670aa4e764d3db575b7bbb075a33707759045d8745985b3742c1b0373be14ec7278be2070227bd66f7a8d556f36b6b86f0e63416ee525036dbfad186ce0bd3b6cd46e566afb3f026aeac5db6a866f276a75398c6a498d1169904ec96941528867af13ba6716b47364ede01564bb1a68644d15206430b85d63ff7f4763d8096f6371691461b0ce8d619f6a4560c081b7608a602b60364b42601cf8d15fecffb25bf8a09c5b8a9b545b1760205a910ab5595bb8d458917386567ab1f456713ef9556cf3eb555e780a533db7de5325690852eda10b51a2f1b5516466394fb0e21d4f85907a4f1c75a54f01e97c4d8457f24cfebf194c8d80f44b43cfa04b36c4a0
  | 8, 3 => 0x98e1de9b97b3be8395cb9afe95b97c50956af0e495546bd094ea21509460030e94213f909406f9df93a06ffc93080b4c92e1305c92a88494928a057690dec3a290943691903af60b8ffad9b98f95124e8ed4acb68dbf9f568ca877188c27a7848c0b847c8ac1d32889e60ac889941c6688c8f86088a3b6dc8828e6b7881c49d687abe572877f470c872633628646d6de861a5c8185a3bc0f857f3777851f22be84fccbd184d0ab2d84135e9584013fe783c8635f83b31a7d83490ab082fc9636824ebd768128f3f381127705809d616c80067e947f2d59fd7dd7bdf57db0481d7d57e2b57c3a52057af98ef17a98c0657a076bf27937382478e4f5a2779b444e
  | 8, 4 => 0xc7abb727c6dc9e7ac5825014c5547d17c52d073fc3753fb4c33bcbb0c2157f87c169a7a0c1522335c11b76cfc0edcc81c088584ac026c9e4bf75efa6be2c3e52bdf4d4f6bb553d6fbb32f41dba322c81ba11faf3b9653685b8db3bf4b806c79fb800f691b7794bf6b6ff2650b6b375dab5f481dbb5e0fc76b3f4538ab1f1f8aeb19e29acb1838f47b15805aaaf99e6ccaf359018af0a244eae9fb3e9ae3841bcae08364cabd45145aba7945fab75d046a99d0106a8fdcabba8aceb64a708bb6da64e8b36a6183f77a2878a77a08ce91f9deb9d439dc6e8679cee05e09c26fc249bca85189b4c7f429b2fddca9b0132a19a80d3c49a1c14dc9a02cdee9946354f
  | 8, 5 => 0xec85e6b5ec663512ec01c0ebeb406b8feb1c83beeac36ef1ea5d0618ea36d74ae9f6ba3be88d9bf5e7311744e72b167be6a45857e6527f1ce62388c3e5685c65e5563db7e3e1ec07e3a3bb46e27df1c3e2760958e2182b15e08821eae042b81ddf3e7096df1b03fddf0b1436dd44ebefdb27b5cbdabcacbbda067d68da025fd3d963f390d8fc9c9fd7fdd228d7c5a81ed7b2eb4bd7593a2fd753c3f4d6494dafd6363344d5be2d13d5053b33d358ca24d271ba71d20f18d0d03a22d3cedaf033ce16f6e3cdef810bcddc3d11cd52d7cdcccd458fcca5cfb7cc2257dbcad7f953ca965058ca93785dca1e5d15c98e47ffc972257ac9123a57c90dcec6c8bac5fa
  | 8, 6 => 0xff652815fee14d72fe777aaafd2dc956fd1304b1fcd4c3e5fcbe9363fc4e4806fb7112acfb6d2ecffaa3a2ccf7a272fef75ba0adf5b500def542c7dcf5380deef44d6af7f42e45c1f3181916f071128bf029aa86ee18b783edacebaceda087bded03ec8bece124ddeccf062fec907bd6
  | 9, 0 => 0xfe971ab2f9554771f92dd199f61649e1eab44034c708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430ba47a138b749d50ab40748eeb158ad0fb03b1c5fa4234630a0e187959437159c8ff96af68302b3d677cbd18269904ec962a89ff75d017f514e31041e46d9577144efaef6448b58423ef2c9303ba453602f71dd0629b5cb38242a74e0196926bf1957081117a485a0167ebc1d0bc67278043aed2d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1026a8106041e610c104900e3a40a9060a00000000388420540a32a41828000042508304c12020d29060a004041a510c1403002026a8106040050508304c10004c9880918090499510c1403e21820b0828060046548304c00006202c829808000000000006e0a12a41828000002014028c080040a1060982000000000000280932a2182807d902816305001028aa9060a0070505510c14030022aa4182601c83041620500102c41820920000016420c1304ec80c0b1828060025408008c08820d28860a01a641a510c1403
  | 1 => 0x2020b01060400068c4048c0400c21aa03180c641a520c140000212a41826000006948304c022a0d29060a000001805808302003028a8106040056081028c0800c0a90809810008105808302000000010820a0020490304c10004a82c62180f0519510c14038ca900b1828000036408048c080000108031028001a354083020000084182409c146548305002120d29060a00000c40181230140834a418280041610c104900c3cc418209200001950280230200300848146049d610c104900c00408100918107899510c1403
  | 2 => 0x16424800000012a62100801883040a300000006a81040400610c1048c0c006088209181800003048120400312808146000000002028808008a9820518000149520c1300002880b1826060042012304c10008ca926098000099510c130300034a218260600000c40488040040a906098000059058c1303001aa0100c6060010544304c0c008498205180001883041230000010050246040006808048c0b928aa9060a0000000310062018c9820b1028008142548305000000d12a621808001a20402302
  | 3 => 0x1028a98260000000d50188040060a2a2098180000240c1204001820b1026000040548304c00004c82c609800015830505303001b20b08260600000110288100080a886098180000204082020018240824600000000a048808000002c62100801843040630300000a42024040040416304c00004098205180000000180e201000b00b18260600000080088080000010091010019430406303001b20a80c6060030515204c0000001a2051020004130406303001b20b20a606000010102080800000246090200115510c1303
  | 4 => 0x10244040035402028c00008c98205180000d54040a300003108a98260000000c1028810000002805101000c102812300000000000c2020000115310804000021260902001090080a30200000629884020010416304c0c00000100510100119510c130300000848104040026416414c0c00ca9820318180000520c1200000002a01c4020000016020808006c80c09181800c1058413030000000014208000000a008808000000000000800d905909302002020b1826060051544304c0c006080c091818000000000007
  | 5 => 0x409824080020416304c000060a2a05180001953040a30000000000000060000000000014008c82c409800000002408202000004a80440400000162048080060a82849800000000006105002b060a126000036416204c00000100c09181800000000a105001300b1826000001816304c0c00ca1820518000000501092020020aa21826060000115008808006aa120518000148058c1300001b20b2126000046416304c00000020a621008000001812201000008a81040400000020288100060a02031818001a30412303
  | 6 => 0x102050246040000101008808000001c09100800004540620100182849026000036415028c00000002c849010000202812300002126a814600000008104880800000000000200115058c130000034608246000062501028c080060a020518000000531052010000040814404000009400880800001a8031008000a058c1300000000001420e003640a048c00008a80405180000000010510100290608146080042402028c00000021a62100800004040a20200004050246040061115304c0c000022a4090100109058c1300
  | 7 => 0x1882020000149304800000018284900000003040a200000000a8144000000109028808000000c0910180000058c12030000000182208000011530480c000028a60901800003050120000000010244000000000048404000020a0110180000058c12000000060824406000000a048800000000005081000000080a2000000060a0240600000d501880c0000202051000000000812203000006080c40600000c110480c00002120110100000510c1203000006a81440000000c141480c000000403101800005110d201
  | 8 => 0x1c202000001610480c000020a031008000010412203000008a8824060000081028810000022a609000000010406203000000b10240000000003144040000000010820000045481200000000b20a406000010101880c0000102091000000000081102000000a8144040000000204410000022a051010000000002102000000a80c4060000115028800000000004081000002040a20000000a0a124000000109204808000022a031018000030481200000008280c40600001090088000000212051000000030412200
  | 9 => 0x21000000000024206000000041440c00000004088000000000121020000000212200000000010440c00000000508000000001091020000000182206000000040440c00000008088000000000121000000000182200000000000840c0000000030818000000009102000000020220400000004344040000282849010000042481200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0xa870361a0c8600c170b0542813098482210078381a0c058281208038180a04018080200
  | 5, 1 => 0x138805a2200820580f098ac562a148a04e2612890461e020044421100202c030f8783a00
  | 5, 2 => 0x1d0607404100bc72041c09402331b8286c35000d0661e0c87864140f0346230100bc5c0b
  | 5, 3 => 0x158e87c100f0b854141806420181d0ac560f058f47422150c428181e0581a0d0d0ec6604
  | 5, 4 => 0x588032302210c5603020a82000158c0201f111084413130884e3e05820820e200fc3803
  | 5, 5 => 0x347c260a0941e19238702026230284c1806914582b
  | 6, 0 => 0x1d174b85a2c96cb45906160ae56158ac98552a14ca4511d0aca04f27134984b241289248
  | 6, 1 => 0x2b1b0566b35040b412241689e5934840d06533998ca4b30990566331168c2602417cbc3a
  | 6, 2 => 0x3e0aca07a3d9e8f2103c1d4ee762a1d4b450251d0a0731d1c8e25c38120c42b379b89e6d
  | 6, 3 => 0x3a14205a3d211002b15999008315920944a412050050060ccc04d2e0ac567e279fcfc7d
  | 6, 4 => 0x6940ea8f2796cea8e15a35188b37128208a15a2020653b130987544831025040a210e86
  | 6, 5 => 0x4b9f80e962d1a4b87528254e26138928183a198e9287b499e5241048a4056873d1c8562b
  | 6, 6 => 0x47140be794f1353a4f2d9c4767a241989a3b4e1ac204d4d98066101d269325a26a60c868
  | 6, 7 => 0x43810d2a508128967d51290906a4493c742b30010569051a8942653c13c9e7050048949f
  | 6, 8 => 0x271655e7c26a68884d1d1289a91571d4dcad4193096ac432ac0eaa38aa550a738a98948a
  | 6, 9 => 0x340e8565a2d1f8fc50279756ab45998c88b2241a562584813cf29e28221604c469c4b4a4
  | 6, 10 => 0x15a7d74a1280cd72ad5c1690eb72d224d46215a9c9e7e3d1749e2b039aceab63e840b44e
  | 6, 11 => 0x6a9920606013d7e8a532cd7cb25e8ac240d43040a0745e13c9c695021176563c2bcee92
  | 6, 12 => 0x429295c7a1d0ac9e3a488ac88483a92912482522474a4159609e87618e956c21d205820c
  | 6, 13 => 0x5e290743b3f31c9ac63a840acc5450ac245a49240ba5a28195628e03930568d259c40ec4
  | 6, 14 => 0x241689a0d5b9a0e26a0d0ad1e9f2d0e8e0502d2311810652f8c6c948968244a3d320a0a4
  | 6, 15 => 0x920824613c0e856753ba2940754d1a598503d128b644279c4ea2b27214a60c659ac0870
  | 6, 16 => 0x2e9a90810279a494ae3aa6958cf312ad84ce08281404f451759a675392c9e4f269114c10
  | 6, 17 => 0x588acb46a492c5207a2c0ad70d228141387559b44e2cc3d234b0952d1289e75680acfc04
  | 6, 18 => 0x1d0ed36503a2250a5d6a938745b1d169065a6a1c8565306304942b41140c26c1596856d3
  | 6, 19 => 0x521689e4e688ac884825360744f5b0cd2cd7331c89ed631230ba2b29a0d6e7e25a84fc62
  | 6, 20 => 0x3d0e8ea501d13c9e3a390acca9a15940a64858840c807559d58467283540e4f44a08f8b8
  | 6, 21 => 0x3a834fa1027128a099198ac74d92e94056a8380acf4651d2b8ea7515a68769b081882050
  | 6, 22 => 0x31165188c3f2dca68a158496e2b28218e8836d278769940140565b15960be8226a8818b4
  | 6, 23 => 0x5a1e8ce2b6e96896dc5bb0d4090389e8084a3d2a074db68a242089509e99e4e27a209a4c
  | 6, 24 => 0x2ea7cea7e34b29927509129864f6d2ad3cc24b28d0edf1db789a542793cb6613a9292e4d
  | 6, 25 => 0x3125d4a81701f16e1044981827a321289e8238aacf4753d16c9c3a541690a1058830e050
  | 6, 26 => 0xda2b26adca8561da5c7404251401850
  | 7, 0 => 0x779c92e724639ddc8c72231d8ed7639dc8eb4d1c9d4e973ba1ce0c7338dcae471a15c4e1
  | 7, 1 => 0x753e418c87c3a9ee977b3d1eae27a3adc80c43ba820d579b21ce7e79995e49f5da91e2f0
  | 7, 2 => 0x8327ce4e982bb1e4e364411d503812892f0180401fe8776a15fc7230bf5c2fc7dbe9d00c
  | 7, 3 => 0x81b9d18f670bce16e47cb91f8ef77995dae873b85d10a72424ac97743e211074fbf9f061
  | 7, 4 => 0x464021cee7bbb9c8d972385c60c86b8e02f77c431aae37db8e00d97b841e0873f21d2e2b
  | 7, 5 => 0x5b321f2fc88be1eeed883d020ea7fbe9d6fe87c39df0a86be5e0e530979d4e97e1f92ee7
  | 7, 6 => 0x77c4de8f0893a9f29743b91fe5670b85c8ff42b99eafc7523118f9893b20af6763c9d4f9
  | 7, 7 => 0x74bad18857e0adc8d567831cd14723922af77423056eb7423145147c83212ee7cb8dc6f0
  | 7, 8 => 0x7642dc8977e3adff0c82baa3109812e9c7178b43d48f97bbb1c8e57a3a1eef770979c90b
  | 7, 9 => 0x4bba1d1057519634f9083f5e89760c0208ea753d974f37da5e08ee71a305665464650abb
  | 7, 10 => 0x46439ecc87ba312e7e7f95968562fc6dc8e773bb1d2ea732150e972b21de2e16abe0e504
  | 7, 11 => 0x7dc76387e71465b2f087ba988e47339ce4e12b3e190f35dbe820b67223204ee803c90ed6
  | 7, 12 => 0x7840976e42b3c9d50b89392410174bba27137ba5e08d54bc499f04730423f1e82bc9c8c1
  | 7, 13 => 0x463b93eef79b95f8e443a313ee44639118ea743861a9775431e4b484a1dc65f6aa5dc6dc
  | 7, 14 => 0x5d3950a8575041dce74f97a190383429eee77518420f47fc652eea5dbaccb0a43be1f0fc
  | 7, 15 => 0x73bd9c90b72385c3185238d3e5882bc1c6724bbc544d66239daa728c3fdeee14647cbe8c
  | 7, 16 => 0x71bfe2ae684a1de2f815bdd9ee1723fe00eb85399d0e47133d18f915c20b0e1513f1aafc
  | 7, 17 => 0x4d25e08f38c3b50b2290b91dcef7239119023b3e1c6e78e04020ef43a32171c3f466130e
  | 7, 18 => 0x42be12ae18421582ef46179c8e976b9ddee5853be1b0c8e399d0f42fbe9f87e8a25dd4fd
  | 7, 19 => 0x4d3adc2e47fb59e40c7c445dd05739f8e50077a31d42b81bb12ee873c11d05860c70bee4
  | 7, 20 => 0x75159188776c110a9773be56cf5063ae1a8c15bcd2ef07dbe5aceb7546cac0c7345d2ee4
  | 7, 21 => 0x3939821057c195f2f076b9212e38f3e4bf0f91b88acf9741ca3c72462160ae476451c301
  | 7, 22 => 0x32b8daafb7bc91d010723a9d4cf4ba5d2f218bb9ddee64621dd865723b9f8e485a31f8ec
  | 7, 23 => 0x73a5d1914753fdf08c7ca31d4e44bc622ae34bbd50af78f831c6ef7e3bc190c4d3d190ea
  | 7, 24 => 0x439f974cf7543df3127e304e4ec723e1ca567c3b9fafa080313f087515a2a0c3f3e9df1f
  | 7, 25 => 0x7cb8e12f96b3ca32f27abaa16e377959c70279a1d0f1b7c391f2f708215fe564bc019ee6
  | 7, 26 => 0x91a921efa8ac71c8f975b3e1a974ba1dd49772391f10b803856c87853c989094621e32e2
  | 7, 27 => 0x783c1d40c83bc614e47838420f785bc222ea85c39ce9f64429fe2b60bae02877bc79fa97
  | 7, 28 => 0x791ca12f97ca1db2ff7ac55891b063e1aceb2c44c20e47725de410463b9cc5f720add8e3
  | 7, 29 => 0x7621d1887623b1f097159592f1373be5f0ba89355c8e372416209781b8dc2c17ebe1189f
  | 7, 30 => 0x5db8df62b723fe2ae17a2d9e0ea78425f0f08525d186172359d8f40840590f282041188c
  | 7, 31 => 0x2029a2b391aafe4ba1de69776badcc8c2b2921c10793f216e48223056f4
  | 8, 0 => 0x91cae608797499ab256acbe552e644aa5b2d95aee1d2c95c96548593ca651276ac9a4aba
  | 8, 1 => 0x954a1db25873564a97884be5d2e96c96651098cb62b2776c9e572543a164d265dbca4b25
  | 8, 2 => 0x42cce5d2c76bde4d23994965130994ca572698cb65a5f92cbddb2a97cb2552576a165c97
  | 8, 3 => 0x9449e213099c9666ed99cc2612997c425f2d9617e18d596216208595cce5d31994965910
  | 8, 4 => 0x76832632d952164f2d91a16630c064ae5a85974964eba7bc8d0b1042a16532b6acd25abb
  | 8, 5 => 0x96a166526994950ac897ca65933884950b2a8748e5d2e6accd76874bcca5d0c428324b25
  | 8, 6 => 0x884b5752a9a0326885864b52eed95bb6552e96bb6633294c9a673394c8dab2894cbe692d
  | 8, 7 => 0x95bb5912c934be18ed92cbddb2996216530c7948e4eed76c965523934950b329a4ba5f23
  | 8, 8 => 0x92a1e57259297ddb3094cc90f2d92cc6612796cb10b2c794c661289a4d1ef3096c965b2b
  | 8, 9 => 0x92cba592a954cdab2942cc92f32944a24d2597cc820856ab552f2f94cca572a8849666d5
  | 8, 10 => 0x99498bf2992c9e62ba884b263159421e54ed93499752592c964f346ab22632d99caa672d
  | 8, 11 => 0x98cd0bf0c96b564d1076a15ab3397216208591a16532396c42692e96a16652e76cce6931
  | 8, 12 => 0x97a5e18ed5d97e532895031daed42c8e5b2b864bc18d591c325a1098a5ddb2b
  | 9, 0 => 0x5d83018bb5d97cbe0c2faed0a0c2f97d76bb5da15aabb5daecbebb060310a0c2f830bebb
  | 9, 1 => 0x6aaed765f5d97cbe0c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 1 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 2 => checkCutEntry dom_47 roots_47 9 s ws hint
  | 3 => checkCutEntry dom_61 roots_61 9 s ws hint
  | 4 => checkCutEntry dom_23 roots_23 7 s ws hint
  | 5 => checkCutEntry dom_22 roots_22 5 s ws hint
  | 6 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 7 => checkCutEntry dom_7 roots_7 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 31 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 31 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_128 : ∀ i, 128 ≤ i → i < 140 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 140 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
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
private theorem z7_128 : ∀ i, 128 ≤ i → i < 140 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 128 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 140 → Z 7 i = true := (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 42 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 42 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 8 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 8 0 = true)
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

def target (x : Fin 6 → Bool) : Bool := (1084346391355879022 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.or, [4, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [10, 0]⟩, ⟨.not, [10]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [13, 12]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129328__k11_aux

theorem PEqualNP.Outside.V_meta_129328__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1084346391355879022 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1084346391355879022 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129328__k11_aux.upper, PEqualNP.Outside.V_meta_129328__k11_aux.lower⟩
