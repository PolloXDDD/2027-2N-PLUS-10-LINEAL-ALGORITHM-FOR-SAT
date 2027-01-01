#include <bits/stdc++.h>
using namespace std;using C=vector<int>;using F=vector<C>;using Clock=chrono::steady_clock;
struct Limit{const char* why;};
struct Budget{Clock::time_point end;long long ticks=0;void check(){if((++ticks&1023)==0&&Clock::now()>end)throw Limit{"time"};}};
bool has(const C&c,int x){return find(c.begin(),c.end(),x)!=c.end();}
F clean(F f){F r;for(auto&c:f){bool t=false;for(int x:c)if(has(c,-x)){t=true;break;}if(!t)r.push_back(move(c));}return r;}
F pairReduce(F f,bool equal,Budget& b){for(auto&p:f)for(auto&q:f){b.check();for(int i:p)if(i>0&&has(q,-i)){int best=0;for(int j:p)if(abs(j)!=i&&(equal?j<0:j>0)&&has(q,-j)&&(!best||abs(j)<best))best=abs(j);if(best){for(auto&c:f)for(int&x:c)if(abs(x)==i)x=(x>0?1:-1)*(equal?best:-best);return clean(move(f));}}}return f;}
F triangle(F f,int n){f=clean(move(f));vector<int>p(n+1,-1),q(n+1,-1),pc(n+1),qc(n+1);for(int k=0;k<(int)f.size();k++)for(int x:f[k]){int i=abs(x);if(x>0){if(p[i]!=k){p[i]=k;pc[i]++;}}else if(q[i]!=k){q[i]=k;qc[i]++;}}for(int i=1;i<=n;i++)if(pc[i]==1&&qc[i]==1){C c;for(int x:f[p[i]])if(abs(x)!=i)c.push_back(x);for(int x:f[q[i]])if(abs(x)!=i)c.push_back(x);F r{c};for(int k=0;k<(int)f.size();k++)if(k!=p[i]&&k!=q[i])r.push_back(move(f[k]));return clean(move(r));}return f;}
// Ordered expression interning preserves structural equality, not commutative equality.
// No DPLL, CDCL, memoized substitution, dynamic variable order or early termination.
struct Expr {
 struct N{int t,a,b;bool operator==(const N& x)const{return t==x.t&&a==x.a&&b==x.b;}};
 struct H{size_t operator()(const N& x)const{return(size_t(x.t)*1000003+x.a)*1000003+x.b;}};
 vector<N> nodes;unordered_map<N,int,H> index;Budget& budget;long long visits=0;
 Expr(Budget& b):budget(b){}
 int intern(int t,int a,int b){budget.check();N x{t,a,b};auto it=index.find(x);if(it!=index.end())return it->second;if(nodes.size()>=200000)throw Limit{"nodes"};int id=nodes.size();nodes.push_back(x);index[x]=id;return id;}
 int constant(bool b){return intern(0,b,0);}int atom(int l){return intern(1,abs(l),l>0);}
 int smart(int t,int p,int q){budget.check();N a=nodes[p],b=nodes[q];if(t==2){if(a.t==0&&!a.a)return p;if(b.t==0&&!b.a)return q;if(a.t==0&&a.a)return q;if(b.t==0&&b.a)return p;}else{if(a.t==0&&a.a)return p;if(b.t==0&&b.a)return q;if(a.t==0&&!a.a)return q;if(b.t==0&&!b.a)return p;}return intern(t,p,q);}
 int compressed(int t,int p,int q){budget.check();if(p==q)return p;N a=nodes[p],b=nodes[q];if(a.t==1&&b.t==1&&a.a==b.a&&a.b!=b.b)return constant(t==3);return smart(t,p,q);}
 int cnfExpr(const F&f){int root=constant(true);for(auto c=f.rbegin();c!=f.rend();++c){int r=constant(false);for(auto l=c->rbegin();l!=c->rend();++l)r=smart(3,atom(*l),r);root=smart(2,r,root);}return root;}
 int compressExpr(int e){budget.check();++visits;N x=nodes[e];if(x.t<2)return e;int p=compressExpr(x.a),q=compressExpr(x.b);return compressed(x.t,p,q);}
 int compressedSubstitute(int e,int i,bool b){budget.check();++visits;N x=nodes[e];if(x.t==0)return e;if(x.t==1)return x.a==i?constant(x.b?b:!b):e;int p=compressedSubstitute(x.a,i,b),q=compressedSubstitute(x.b,i,b);return compressed(x.t,p,q);}
 int compressedProjection(int e,int i){int p=compressedSubstitute(e,i,false),q=compressedSubstitute(e,i,true);return compressed(3,p,q);}
 bool evalExpr(int e){budget.check();N x=nodes[e];if(x.t==0)return x.a;if(x.t==1)return !x.b;if(x.t==2)return evalExpr(x.a)&&evalExpr(x.b);return evalExpr(x.a)||evalExpr(x.b);}
 bool compressedDecision(const F&f,int n){int e=compressExpr(cnfExpr(f));for(int i=1;i<=n;i++)e=compressedProjection(e,i);return evalExpr(e);}
};
// Faithful unifiedDecision: evaluate reduced expression, then original in BOTH branches.
struct Result{int ans=-1;long long work=0,nodes=0;double ms=0;const char*reason="ok";};
Result solve(const F&f,int n,double sec=0.5){auto start=Clock::now();Budget b{start+chrono::duration_cast<Clock::duration>(chrono::duration<double>(sec))};Result r;try{auto reduced=triangle(pairReduce(pairReduce(f,false,b),true,b),n);Expr e(b);bool test=e.compressedDecision(reduced,n);r.work=e.visits;r.nodes=e.nodes.size();Expr orig(b);if(test)r.ans=orig.compressedDecision(f,n);else r.ans=orig.compressedDecision(f,n);r.work+=orig.visits;r.nodes=max<long long>(r.nodes,orig.nodes.size());}catch(Limit&l){r.reason=l.why;}r.ms=chrono::duration<double,milli>(Clock::now()-start).count();return r;}
long long literalCount(const F&f){long long s=0;for(auto&c:f)s+=c.size();return s;}
// Independent brute-force oracle ONLY for small benchmark references, never called by solve().
int brute(const F&f,int n){for(int a=0;a<(1<<n);a++){bool ok=true;for(auto&c:f){bool t=false;for(int x:c)t|=bool((a>>(abs(x)-1))&1)==(x>0);if(!t){ok=false;break;}}if(ok)return 1;}return 0;}
int main(int argc,char**argv){string mode=argc>1?argv[1]:"all";cout<<"suite,n,instances,sat_expected,unsat_expected,disagreements,unknown,visit_count_over_2n10,max_expr_visits,max_unique_nodes,seconds\n";if(mode!="large")for(int n:{3,4}){vector<C>cs;int k=pow(3,n);for(int j=0;j<k;j++){C c;int t=j;for(int i=n;i>=1;i--,t/=3)if(t%3)c.push_back(t%3==1?i:-i);reverse(c.begin(),c.end());cs.push_back(c);}long long count=0,sat=0,err=0,unk=0,bv=0,mw=0,mn=0;auto start=Clock::now();auto test=[&](F f){auto r=solve(f,n);int b=brute(f,n);count++;sat+=b;err+=r.ans>=0&&r.ans!=b;unk+=r.ans<0;bv+=r.work>2*literalCount(f)+10;mw=max(mw,r.work);mn=max(mn,r.nodes);};test({});for(auto&a:cs){test({a});for(auto&b:cs){test({a,b});for(auto&c:cs)test({a,b,c});}}cout<<"exhaustive,"<<n<<','<<count<<','<<sat<<','<<count-sat<<','<<err<<','<<unk<<','<<bv<<','<<mw<<','<<mn<<','<<chrono::duration<double>(Clock::now()-start).count()<<endl;}
if(mode=="small")return 0;mt19937 rng(42);ofstream detail("mumup_unified_large.csv");detail<<"suite,n,rep,clauses,literals,expected,result,expr_visits,unique_nodes,milliseconds,stop\n";for(int n:{20,50,100,300,1000,3000})for(int mode=0;mode<3;mode++){const char*name=mode==0?"planted":mode==1?"chain_sat":"chain_unsat";auto start=Clock::now();long long err=0,unk=0,bv=0,mw=0,mn=0;for(int rep=0;rep<3;rep++){F f;if(mode==0){for(int j=0;j<3*n;j++){int a=1+rng()%n,b=1+rng()%n,c=1+rng()%n;f.push_back({a,-b,-c});}}else{f.push_back({1});for(int j=1;j<n;j++)f.push_back({-j,j+1});if(mode==2)f.push_back({-n});}auto r=solve(f,n,0.2);int e=mode!=2;err+=r.ans>=0&&r.ans!=e;unk+=r.ans<0;bv+=r.work>2*literalCount(f)+10;mw=max(mw,r.work);mn=max(mn,r.nodes);detail<<name<<','<<n<<','<<rep<<','<<f.size()<<','<<literalCount(f)<<','<<e<<','<<r.ans<<','<<r.work<<','<<r.nodes<<','<<r.ms<<','<<r.reason<<endl;}cout<<name<<','<<n<<",3,"<<(mode!=2?3:0)<<','<<(mode==2?3:0)<<','<<err<<','<<unk<<','<<bv<<','<<mw<<','<<mn<<','<<chrono::duration<double>(Clock::now()-start).count()<<endl;}}
