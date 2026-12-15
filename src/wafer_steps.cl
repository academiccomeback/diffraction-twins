// Yee leapfrog update for a single scattering frequency. Positive z enters
// the substrate. Grid edges carry E and dual edges carry normalized H.
// x and y wrap only in the infinite grating calculation. A finite device
// has absorbing layers on all six faces. Lambda, pitch and time are supplied
// by wafer_fdtd.py. The polarization current is supported on the relief.
inline float2 damp(float2 delta, __global float2 *history, const int i, float2 ab) {
    float2 h = mad(ab.x,history[i],ab.y*delta);
    history[i]=h;
    return delta+h;
}

// 'electric' selects the integer E locations, backward curl and drive.
// At the half-integer H locations use the forward curl and negative sign.
// CPML coefficients are evaluated at the position of the derivative.
__kernel void advance(
    const int electric, const float S,
    __global const float * restrict ux, __global const float * restrict uy,
    __global const float * restrict uz,
    __global float * restrict vx, __global float * restrict vy, __global float * restrict vz,
    __global float2 * restrict bx, __global float2 * restrict by, __global float2 * restrict bz,
    __global const float2 * restrict cx, __global const float2 * restrict cy,
    __global const float2 * restrict cz,
    __global const float4 * restrict layer, __global const float4 * restrict patch,
    __global const float2 * restrict bare, const float2 df, const int axis, const float contrast) {
    const int x=get_global_id(0), y=get_global_id(1), z=get_global_id(2);
    const int xy=x+y*NX, i=xy+z*NX*NY;
    const int d=electric?-1:1;
    const int I=i+((x+d)<0 ? NX-1 : ((x+d)>=NX ? 1-NX : d));
    const int J=i+NX*((y+d)<0 ? NY-1 : ((y+d)>=NY ? 1-NY : d));
    const int K=i+NX*NY*((z+d)<0 || (z+d)>=NZ ? 0 : d);

    const float ax=ux[i], ay=uy[i], az=uz[i];
    float2 dx=(float2)(uy[I]-ay,uz[I]-az)*d;
    float2 dy=(float2)(uz[J]-az,ux[J]-ax)*d;
    float2 dz=(float2)(ux[K]-ax,uy[K]-ay)*d;
    #if SIDE > 0
    if(x<SIDE || x>=NX-SIDE){
        int j=(x<SIDE ? x : x-NX+2*SIDE)+2*SIDE*(y+NY*z);
        dx=damp(dx,bx,j,cx[x]);
    }
    if(y<SIDE || y>=NY-SIDE){
        int j=x+NX*((y<SIDE ? y : y-NY+2*SIDE)+2*SIDE*z);
        dy=damp(dy,by,j,cy[y]);
    }
    #endif
    if(z<EDGE || z>=NZ-EDGE){
        int j=xy+NX*NY*(z<EDGE ? z : z-NZ+2*EDGE);
        dz=damp(dz,bz,j,cz[z]);
    }
    const float3 curl=(float3)(dy.x-dz.y,dz.x-dx.y,dx.x-dy.y);
    if(!electric){
        vx[i]-=S*curl.x;
        vy[i]-=S*curl.y;
        vz[i]-=S*curl.z;
    }else{
        const float4 cell=layer[z];
        float3 perm=(float3)(cell.x,cell.x,cell.z);
        const float3 loss=(float3)(cell.y,cell.y,cell.w);
        float3 drive=(float3)(0.f);
        if(z>=TOP && z<=ZERO){
            float3 delta=patch[xy].xyz*contrast;
            if(z==TOP || z==ZERO)delta.xy*=.5f;
            if(z==ZERO)delta.z=0.f;
            perm+=delta;
            // Subtract the exact bare-stack solution of the 1D grid. Only
            // the real dielectric contrast in the ridge is a source.
            #if PROFILE > 0
            // Focused illumination. The precomputed vector background
            // occupies just the patterned box, with the same Yee offsets.
            if(x>=PAD && x<NX-PAD && y>=PAD && y<NY-PAD){
                const int span=(NX-2*PAD)*(NY-2*PAD)*(ZERO-TOP+1);
                const int a=x-PAD+(NX-2*PAD)*(y-PAD+(NY-2*PAD)*(z-TOP));
                drive=delta*(float3)(dot(bare[a],df),dot(bare[a+span],df),
                                    dot(bare[a+2*span],df));
            }
            #else
            const float e=dot(bare[z],df);
            if(axis==0)drive.x=delta.x*e;
            else drive.y=delta.y*e;
            #endif
        }
        const float3 old=(float3)(vx[i],vy[i],vz[i]);
        float3 value=((perm-loss)*old+S*curl-drive)/(perm+loss);
        if(z==0 || z==NZ-1)value.xy=(float2)(0.f);
        #if SIDE > 0
        if(x==0 || x==NX-1){value.y=0.f;value.z=0.f;}
        if(y==0 || y==NY-1){value.x=0.f;value.z=0.f;}
        #endif
        vx[i]=value.x;
        vy[i]=value.y;
        vz[i]=value.z;
    }
}

// Complex phasors over an integer number of periods. Integrate only the
// thin patterned slice and one independent plane higher up in air.
__kernel void record(
    __global const float * restrict x, __global const float * restrict y,
    __global const float * restrict z, __global float2 * restrict field,
    const float2 phase, const int first) {
    int a=get_global_id(0), b=get_global_id(1), c=get_global_id(2);
    int m=get_global_size(0), n=get_global_size(1), count=get_global_size(2);
    int k=c==count-1 ? MON : TOP+c;
    int row=a+PAD+NX*(b+PAD+NY*k);
    int col=a+m*(b+n*c);
    int block=m*n*count;
    if(first){
        field[col]=phase*x[row];
        field[col+block]=phase*y[row];
        field[col+2*block]=phase*z[row];
    }else{
        field[col]+=phase*x[row];
        field[col+block]+=phase*y[row];
        field[col+2*block]+=phase*z[row];
    }
}
